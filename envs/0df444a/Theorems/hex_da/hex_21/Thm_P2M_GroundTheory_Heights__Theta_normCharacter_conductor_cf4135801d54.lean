-- Prove2me | Theorems.hex_da.hex_21.Thm_P2M_GroundTheory_Heights__Theta_normCharacter_conductor_cf4135801d54
-- name    : P2M_GroundTheory_Heights__Theta_normCharacter_conductor_cf4135801d54
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:58:34.746248+00:00
-- url     : https://prove2.me/theorems/da218e96-6859-5501-9506-70b1ece23446
-- title:
--   P2 M Ground Theory Heights  Theta norm Character conductor cf4135801d54: P2 M Ground Theory Heights  Theta norm Character conductor cf4135801d54
-- statement:
--   The P2 M Ground Theory Heights  Theta norm Character conductor cf4135801d54 construction uses the P2 M Ground Theory Heights  Theta norm Character conductor cf4135801d54 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AlgebraicHecke/Characters.lean#L175-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AlgebraicHecke/Characters.lean#L175-L176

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

theorem P2M_GroundTheory_Heights__Theta_normCharacter_conductor_cf4135801d54 : (normCharacter E LL ι).conductor = ⊤ := by sorry

alias «GroundTheory».«Heights₂».«Theta».«normCharacter_conductor» := P2M_GroundTheory_Heights__Theta_normCharacter_conductor_cf4135801d54
