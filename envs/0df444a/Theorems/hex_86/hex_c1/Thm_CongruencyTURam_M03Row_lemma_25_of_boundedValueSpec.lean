-- Prove2me | Theorems.hex_86.hex_c1.Thm_CongruencyTURam_M03Row_lemma_25_of_boundedValueSpec
-- name    : CongruencyTURam.M03Row.lemma_25_of_boundedValueSpec
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T21:16:33.460552+00:00
-- url     : https://prove2.me/theorems/86c1c83f-f43b-5b6c-be98-7b7cb033427f
-- title:
--   Full Lemma 25 strongly-polynomial RAM solver conditional on BoundedValueSpec
-- statement:
--   Reduces Lemma 25 of Nägele, Santiago and Zenklusen (strongly-polynomial interval approximation for TU-appendable linear objectives) completely to BoundedValueSpec by composing lemma_25_from_row_solver with rowSolver_of_boundedValueSpec.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_c0.hex_a5.Def_CongruencyTU_Appendable
import Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath
import Definitions.hex_e5.hex_1a.Def_CongruencyTU_M03ValueSpec

open CongruencyTU CongruencyTU.M03
set_option autoImplicit false

theorem CongruencyTURam.M03Row.lemma_25_of_boundedValueSpec (hval : BoundedValueSpec) :
    ∃ (P : Program) (p q : Polynomial ℕ), ∀ (Q : RInst) (d : Fin Q.n → ℤ),
      Q.Valid → Q.Feasible → IsTUAppendable Q.T d →
      DetRunOK P (Q.enc ++ encVec d) p q ∧
      ∃ ℓ u : ℤ, detOut P (Q.enc ++ encVec d) p = [ℓ, u] ∧
        u - ℓ ≤ (Q.m : ℤ) - Q.R.card ∧
        (Q.Feasible ↔ ∃ x, Q.IsSol x ∧ ℓ ≤ d ⬝ᵥ x ∧ d ⬝ᵥ x ≤ u) := by sorry
