-- Prove2me | Theorems.hex_b1.hex_ca.Thm_GlobalTheory_LinRed_Model_finiteDimensional_of_trivial_isAdmOn
-- name    : GlobalTheory.LinRed.Model.finiteDimensional_of_trivial_isAdmOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:46:21.5593+00:00
-- url     : https://prove2.me/theorems/b1ca7f03-390c-5e5f-af6d-304abd60a246
-- title:
--   Model: finite Dimensional of trivial is Adm On
-- statement:
--   The Model construction uses the finite Dimensional of trivial is Adm On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/FiniteDimensionalOfTrivialIsAdmOn.lean#L54-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/FiniteDimensionalOfTrivialIsAdmOn.lean#L54-L71

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_99.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_FiniteDimensionalOfTrivialIsAdmOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.LinRed GlobalTheory.LinRed.Model
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.LinRed.Model.finiteDimensional_of_trivial_isAdmOn {G : Set (Matrix (Fin n) (Fin n) ℂ)}
    (h : IsAdmOn G (fun _ => (1 : H →L[ℂ] H))) : FiniteDimensional ℂ H := by sorry
