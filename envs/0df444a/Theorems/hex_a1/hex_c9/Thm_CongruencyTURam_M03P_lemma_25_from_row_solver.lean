-- Prove2me | Theorems.hex_a1.hex_c9.Thm_CongruencyTURam_M03P_lemma_25_from_row_solver
-- name    : CongruencyTURam.M03P.lemma_25_from_row_solver
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-13T17:19:15.591257+00:00
-- url     : https://prove2.me/theorems/a1c98e75-1291-5988-8649-6790373d73ee
-- title:
--   Reduction of Lemma 25 to feasible TU row optimization on the integer RAM
-- statement:
--   Assume RowSolver, a deterministic strongly polynomial integer RAM program that finds a point of a feasible TU system or maximizes a specified constraint row. Then a single deterministic strongly polynomial integer RAM program computes the interval of Lemma 25 for every feasible valid R-CCTUF instance and TU-appendable d. Its width is at most m − |R| and restricting dᵀx to this interval preserves feasibility. The existence of RowSolver remains a hypothesis.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_c0.hex_a5.Def_CongruencyTU_Appendable
import Definitions.hex_e7.hex_5d.Def_CongruencyTU_Pattern
import Definitions.hex_9f.hex_46.Def_CongruencyTU_RamToolkit
import Definitions.hex_58.hex_82.Def_CongruencyTU_M03Data
import Definitions.hex_a9.hex_64.Def_CongruencyTU_M03Machine

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTURam CongruencyTURam.M03P CongruencyTURam.Call

theorem CongruencyTURam.M03P.lemma_25_from_row_solver (lp : RowSolver) :
    ∃ (P : Program) (p q : Polynomial ℕ), ∀ (Q : RInst) (d : Fin Q.n → ℤ),
      Q.Valid → Q.Feasible → IsTUAppendable Q.T d →
      DetRunOK P (Q.enc ++ encVec d) p q ∧
      ∃ ℓ u : ℤ, detOut P (Q.enc ++ encVec d) p = [ℓ, u] ∧
        u - ℓ ≤ (Q.m : ℤ) - Q.R.card ∧
        (Q.Feasible ↔ ∃ x, Q.IsSol x ∧ ℓ ≤ d ⬝ᵥ x ∧ d ⬝ᵥ x ≤ u) := by sorry
