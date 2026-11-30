-- Prove2me | Theorems.hex_9d.hex_cb.Thm_GlobalTheory_T_subClosed_and_perm_and_linearEquiv_invariant_uniM
-- name    : GlobalTheory.T.subClosed_and_perm_and_linearEquiv_invariant_uniM
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:37:08.976225+00:00
-- url     : https://prove2.me/theorems/9dcbc16e-d433-5428-80ba-f8b392b05837
-- title:
--   T: sub Closed and perm and linear Equiv invariant uni M
-- statement:
--   The T construction uses the sub Closed and perm and linear Equiv invariant uni M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SubClosedAndPermAndLinearEquivInvariantUniM.lean#L100-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SubClosedAndPermAndLinearEquivInvariantUniM.lean#L100-L105

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_76.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SubClosedAndPermAndLinearEquivInvariantUniM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory.SeqCx Matrix

theorem GlobalTheory.T.subClosed_and_perm_and_linearEquiv_invariant_uniM : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M], SubClosed (uniM R M) ∧ (∀ l l' : List M, l.Perm l' → l ∈ uniM R M → l' ∈ uniM R M) ∧ ∀ (ψ : M ≃ₗ[R] M) (l : List M), l.map ψ ∈ uniM R M ↔ l ∈ uniM R M := by sorry
