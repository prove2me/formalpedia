-- Prove2me | Theorems.hex_b9.hex_de.Thm_GlobalTheory_RowLev_IsChoice_ne_of_ne
-- name    : GlobalTheory.RowLev.IsChoice.ne_of_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:24:42.196817+00:00
-- url     : https://prove2.me/theorems/b9de198b-b67f-5755-a215-4e1c0159a503
-- title:
--   Is Choice: ne of ne
-- statement:
--   The Is Choice construction uses the ne of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsReductionActionChosenPlaces.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsReductionActionChosenPlaces.lean#L35-L48

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_7a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMemKsetActsAsGLModSplitPrimeStatement
import Definitions.hex_e9.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialModChosenPrimesIffMemKgStatement
import Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsReductionActionChosenPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
open GlobalTheory GlobalTheory.RowLev

theorem GlobalTheory.RowLev.IsChoice.ne_of_ne {I : AutInst} {g : Fin 2 → ℕ} {Pl : Fin 2 → Type}
    {w : ∀ k, Pl k → HeightOneSpectrum (𝓞 I.E)} (h : IsChoice I g Pl w) {a b : Σ k, Pl k} (hab : b ≠ a) :
    w b.1 b.2 ≠ w a.1 a.2 ∧ ¬ IsConj I (w a.1 a.2) (w b.1 b.2) := by sorry
