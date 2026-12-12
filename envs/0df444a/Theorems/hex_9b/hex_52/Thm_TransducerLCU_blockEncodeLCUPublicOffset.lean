-- Prove2me | Theorems.hex_9b.hex_52.Thm_TransducerLCU_blockEncodeLCUPublicOffset
-- name    : TransducerLCU.blockEncodeLCUPublicOffset
-- status  : Open
-- author  : @Yuxin
-- created : 2026-12-12T19:35:56.968434+00:00
-- url     : https://prove2.me/theorems/9b526a20-291c-53fb-b2ba-1fb487fa9183
-- title:
--   Approximate transducer LCU with a public Hermitian offset
-- statement:
--   Consider a finite shared-slot oracle family of circuits $U_j$ with lengths $C_j$. Let $F$ be a public Hermitian matrix of norm at most $b$ and let $u_j\ge0$. Put $R=b+\sum_j u_j$ and $W=\sum_j u_j C_j$. Assume $C_{\max}\ge1$ and $0<a\le R$. For every $\epsilon>0$ there is a public circuit using $O(C_{\max}\ell(1/\epsilon)+((R+W)/a)\ell(1/\epsilon)^2)$ select queries. On every promised hidden instance, its signal block is within $O(\epsilon)$ of $A/(16a)$, where $A=F+\sum_j u_j\operatorname{block}(U_j)$ and $\|A\|\le a$. Here $\ell(x)=\max\{1,\log x\}$ and all stated constants are uniform. The circuit handles a known matrix term without assigning it any oracle slot.
-- source:
--   Auxiliary public-offset form of https://arxiv.org/abs/2609.40073v1, Secs. 4.2–4.3, pp. 29–31. The bound retains the additive catalyst contribution in Eq. (188).

import Mathlib
import Definitions.hex_a8.hex_a4.Def_TransducerLCU_SharedAccess

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

theorem TransducerLCU.blockEncodeLCUPublicOffset :
    ∃ K : ℝ, 0 < K ∧
      ∀ (Sys Sig Ix : Type) [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
        [Fintype Ix] [DecidableEq Ix] (sig0 : Sig) (r : ℕ) (D : SharedCircuits (Sig × Sys) Ix r)
        (F : Matrix Sys Sys ℂ) (u : Ix → ℝ) (b a ε : ℝ),
        Fᴴ = F → ‖F‖ ≤ b → (∀ j, 0 ≤ u j) → 1 ≤ D.Cmax →
        0 < a → a ≤ b + ∑ j, u j → 0 < ε →
        ∃ circ : OracleCircuit Unit (fun _ => D.SelIdx × (Sig × Sys)) Sys,
          (circ.queryCount : ℝ) ≤ K * (D.Cmax * ell (1 / ε) +
            (b + (∑ j, u j) + ∑ j, u j * D.C j) / a * ell (1 / ε) ^ 2) ∧
          ∀ P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ,
            (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
            (∀ j, IsHermitianBlockEncoding (D.U P j) sig0 (blockOf (D.U P j) sig0)) →
            let A := F + ∑ j, (u j : ℂ) • blockOf (D.U P j) sig0
            ‖A‖ ≤ a →
            ∃ A' : Matrix Sys Sys ℂ, circ.IsBlockEncodingAt (fun _ => D.selQ P) 1 0 A' ∧
              ‖A' - ((16 * a)⁻¹ : ℂ) • A‖ ≤ K * ε := by sorry
