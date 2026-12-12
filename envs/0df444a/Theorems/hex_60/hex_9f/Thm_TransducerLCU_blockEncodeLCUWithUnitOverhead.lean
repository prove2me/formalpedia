-- Prove2me | Theorems.hex_60.hex_9f.Thm_TransducerLCU_blockEncodeLCUWithUnitOverhead
-- name    : TransducerLCU.blockEncodeLCUWithUnitOverhead
-- status  : Open
-- author  : @Yuxin
-- created : 2026-12-12T17:02:58.254821+00:00
-- url     : https://prove2.me/theorems/609f8d4a-de13-5586-9abb-7d99d15eb027
-- title:
--   Transducer LCU with an additive unit term in the amplification budget
-- statement:
--   In the shared-access model of Theorem 4.2, let $W=\sum_j c_j\alpha_j C_j>0$ and $\ell(x)=\max\{1,\log x\}$. There is an absolute constant $K>0$ and an oracle circuit using at most $K(C_{\max}\ell(1/\epsilon)+(1+W/a)\ell(1/\epsilon)^2)$ coherent-select calls. On every promised hidden instance, its exact signal block differs from $A/(16a)$ in operator norm by at most $K\epsilon$. The circuit is fixed from the public data. Combine the free terms into a single Hermitian dilation, lowering the total weight to at most $a+2W$, before using the Cayley transducer. This allows the additive catalyst overhead in the analysis even when some branches have zero oracle slots.
-- source:
--   Adaptation of https://arxiv.org/abs/2609.40073v1, Secs. 4.2–4.3, pp. 29–31, specifically Eqs. (188)–(193).

import Mathlib
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit
import Definitions.hex_a8.hex_a4.Def_TransducerLCU_SharedAccess

open Matrix
open scoped Matrix.Norms.L2Operator
open TransducerLCU

theorem TransducerLCU.blockEncodeLCUWithUnitOverhead :
    ∃ K : ℝ, 0 < K ∧
      ∀ (Sys Sig Ix : Type) [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
        [Fintype Ix] [DecidableEq Ix] (sig0 : Sig) (r : ℕ) (D : SharedCircuits (Sig × Sys) Ix r)
        (c α : Ix → ℝ) (a ε : ℝ),
        (∀ j, 0 < c j) → (∀ j, 0 < α j) → 0 < a → a ≤ ∑ j, c j * α j → 0 < ε →
        0 < (∑ j, c j * α j * D.C j) →
        ∃ circ : OracleCircuit Unit (fun _ => D.SelIdx × (Sig × Sys)) Sys,
          (circ.queryCount : ℝ) ≤ K * (D.Cmax * ell (1 / ε) +
            (1 + (∑ j, c j * α j * D.C j) / a) * ell (1 / ε) ^ 2) ∧
          ∀ (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ) (Am : Ix → Matrix Sys Sys ℂ),
            (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
            (∀ j, IsHermitianBlockEncoding (D.U P j) sig0 (((α j)⁻¹ : ℂ) • Am j)) →
            ‖∑ j, (c j : ℂ) • Am j‖ ≤ a →
            ∃ A' : Matrix Sys Sys ℂ, circ.IsBlockEncodingAt (fun _ => D.selQ P) 1 0 A' ∧
              ‖A' - ((16 * a)⁻¹ : ℂ) • ∑ j, (c j : ℂ) • Am j‖ ≤ K * ε := by sorry
