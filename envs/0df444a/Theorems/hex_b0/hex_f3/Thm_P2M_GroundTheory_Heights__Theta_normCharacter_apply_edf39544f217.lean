-- Prove2me | Theorems.hex_b0.hex_f3.Thm_P2M_GroundTheory_Heights__Theta_normCharacter_apply_edf39544f217
-- name    : P2M_GroundTheory_Heights__Theta_normCharacter_apply_edf39544f217
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:58:33.79879+00:00
-- url     : https://prove2.me/theorems/b0f3087e-44e5-5b0b-bf58-6a5603c4fde8
-- title:
--   P2 M Ground Theory Heights  Theta norm Character apply edf39544f217: P2 M Ground Theory Heights  Theta norm Character apply edf39544f217
-- statement:
--   The P2 M Ground Theory Heights  Theta norm Character apply edf39544f217 construction uses the P2 M Ground Theory Heights  Theta norm Character apply edf39544f217 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AlgebraicHecke/Characters.lean#L164-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AlgebraicHecke/Characters.lean#L164-L169

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_df.hex_67.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_UnitLevels_KrCharsStatements
import Definitions.hex_e4.hex_27.Def_GroundTheory_HeightsAndTheta_Theta_AlgebraicHecke_Characters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open NumberField NumberField.InfinitePlace IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  ComplexConjugate WithZero
open GroundTheory.Global
open scoped nonZeroDivisors
variable (E : Type*) [Field E] [NumberField E] [IsTotallyComplex E]
variable (LL : Type*) [Field LL] [CharZero LL] (ι : LL →+* ℂ)
variable {E LL ι}

theorem P2M_GroundTheory_Heights__Theta_normCharacter_apply_edf39544f217 (I : idealsPrimeTo ((normCharacter E LL ι).modulus)) :
    (((normCharacter E LL ι).toHom I : LLˣ) : LL) =
      ((FractionalIdeal.absNorm ((I : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
        FractionalIdeal (𝓞 E)⁰ E) : ℚ) : LL) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«normCharacter_apply» := P2M_GroundTheory_Heights__Theta_normCharacter_apply_edf39544f217
