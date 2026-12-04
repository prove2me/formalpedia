-- Prove2me | Theorems.hex_59.hex_0c.Thm_GlobalTheory_CharVal_maxV_of_localization_eq
-- name    : GlobalTheory.CharVal.maxV_of_localization_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:27:48.363427+00:00
-- url     : https://prove2.me/theorems/590c25e9-10d2-5e9a-bed0-0176d45d5498
-- title:
--   Char Val: max V of localization eq
-- statement:
--   The Char Val construction uses the max V of localization eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MaxVSpanSingleton.lean#L234-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MaxVSpanSingleton.lean#L234-L255

import Mathlib
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.CharVal
open Formalism.HermitianLatticesTheory Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}
open NumberField IsDedekindDomain
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}

theorem GlobalTheory.CharVal.maxV_of_localization_eq
    (h : _root_.Formalism.HermitianLatticesTheory.localization₂ P.asIdeal I = _root_.Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (1 : Submodule (𝓞 E) E)) :
    _root_.GlobalTheory.CharVal.MaxV P I 1 := by sorry
