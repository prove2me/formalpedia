-- Prove2me | Theorems.hex_5a.hex_01.Thm_GlobalTheory_CMFieldCriterion_isCMField_of_forall_isConj
-- name    : GlobalTheory.CMFieldCriterion.isCMField_of_forall_isConj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:40:47.407084+00:00
-- url     : https://prove2.me/theorems/5a01dc8e-f37b-4fb2-83b8-d86c16fb4be5
-- title:
--   CMField Criterion: is CMField of forall is Conj
-- statement:
--   The CMField Criterion construction uses the is CMField of forall is Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsCMFieldOfForallIsConj.lean#L23-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsCMFieldOfForallIsConj.lean#L23-L38

import Mathlib
import Definitions.hex_8b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsCMFieldOfForallIsConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.ComplexEmbedding
open GlobalTheory GlobalTheory.CMFieldCriterion

theorem GlobalTheory.CMFieldCriterion.isCMField_of_forall_isConj (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    {σ : Gal(K/ℚ)} (hσ : ∀ φ : K →+* ℂ, IsConj φ σ) : IsCMField K := by sorry
