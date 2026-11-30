-- Prove2me | Theorems.hex_95.hex_22.Thm_GlobalTheory_exportAll_of_inputs
-- name    : GlobalTheory.exportAll_of_inputs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:15:13.217603+00:00
-- url     : https://prove2.me/theorems/9522ce1b-11b4-50ed-b14f-237fb998767a
-- title:
--   Global Theory: export All of inputs
-- statement:
--   The Global Theory construction uses the export All of inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistModuleAllCharacterPowersOfAdmissible.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistModuleAllCharacterPowersOfAdmissible.lean#L59-L64

import Mathlib
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_9a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatInOfIndexLe
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistModuleAllCharacterPowersOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory.TwAll

theorem GlobalTheory.exportAll_of_inputs :
    ∀ (D : Formalism.BasicNotions.D7) (bkP : Formalism.MainNotions.BlochKatoReduction.BK D) (E : Formalism.MainNotions.IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ),
      Formalism.MainNotions.IntegralHeckeForms.admitted D bkP E N0 → admissibleIndexBoundAllPowers D.nexp (Formalism.MainNotions.BlochKatoReduction.pin bkP) N0 →
      ∀ i, D.ntw.NonzeroIndexPlace i → goodTwistExistsAllCoprimePowers D.nexp (Formalism.MainNotions.BlochKatoReduction.pin bkP) E N0 i := by sorry
