-- Prove2me | Theorems.hex_56.hex_1d.Thm_TransducerLCU_blockEncodeLCUOfWeightedCostLe
-- name    : TransducerLCU.blockEncodeLCUOfWeightedCostLe
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-12T17:02:58.173034+00:00
-- url     : https://prove2.me/theorems/561df601-02e3-5ee9-9e4c-0388bf6f4a76
-- title:
--   Exact LCU for a weighted query budget at most the target scale
-- statement:
--   In the shared-access model of Theorem 4.2, let $W=\sum_j c_j\alpha_j C_j$. If $W\le a$, there is an oracle circuit using at most $C_{\max}$ coherent-select calls that exactly block-encodes $A/(16a)$ with normalization one. The circuit is selected from public data and must work uniformly whenever the input circuits are Hermitian block-encodings and $\|A\|\le a$. Combine all zero-slot terms into one public Hermitian dilation, then apply ordinary LCU. The total compressed weight is at most $3a$.
-- source:
--   Derived from https://arxiv.org/abs/2609.40073v1, Secs. 2.2 and 4.2, pp. 11 and 29.

import Mathlib
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit
import Definitions.hex_a8.hex_a4.Def_TransducerLCU_SharedAccess

open Matrix
open scoped Matrix.Norms.L2Operator
open TransducerLCU

theorem TransducerLCU.blockEncodeLCUOfWeightedCostLe :
      ∀ (Sys Sig Ix : Type) [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
        [Fintype Ix] [DecidableEq Ix] (sig0 : Sig) (r : ℕ) (D : SharedCircuits (Sig × Sys) Ix r)
        (c α : Ix → ℝ) (a : ℝ),
        (∀ j, 0 < c j) → (∀ j, 0 < α j) → 0 < a → a ≤ ∑ j, c j * α j →
        (∑ j, c j * α j * D.C j) ≤ a →
        ∃ circ : OracleCircuit Unit (fun _ => D.SelIdx × (Sig × Sys)) Sys,
          (circ.queryCount : ℝ) ≤ D.Cmax ∧
          ∀ (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ) (Am : Ix → Matrix Sys Sys ℂ),
            (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
            (∀ j, IsHermitianBlockEncoding (D.U P j) sig0 (((α j)⁻¹ : ℂ) • Am j)) →
            ‖∑ j, (c j : ℂ) • Am j‖ ≤ a →
            circ.IsBlockEncodingAt (fun _ => D.selQ P) 1 0
              (((16 * a)⁻¹ : ℂ) • ∑ j, (c j : ℂ) • Am j) := by sorry
