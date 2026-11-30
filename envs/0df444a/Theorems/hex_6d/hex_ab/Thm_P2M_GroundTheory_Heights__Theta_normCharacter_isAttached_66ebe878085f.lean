-- Prove2me | Theorems.hex_6d.hex_ab.Thm_P2M_GroundTheory_Heights__Theta_normCharacter_isAttached_66ebe878085f
-- name    : P2M_GroundTheory_Heights__Theta_normCharacter_isAttached_66ebe878085f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:58:26.73542+00:00
-- url     : https://prove2.me/theorems/6dabcdc8-6b03-524d-b2af-a3acb2a32f8a
-- title:
--   P2 M Ground Theory Heights  Theta norm Character is Attached 66ebe878085f: P2 M Ground Theory Heights  Theta norm Character is Attached 66ebe878085f
-- statement:
--   The P2 M Ground Theory Heights  Theta norm Character is Attached 66ebe878085f construction uses the P2 M Ground Theory Heights  Theta norm Character is Attached 66ebe878085f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AlgebraicHecke/Characters.lean#L178-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AlgebraicHecke/Characters.lean#L178-L193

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

theorem P2M_GroundTheory_Heights__Theta_normCharacter_isAttached_66ebe878085f : (normCharacter E LL ι).IsAttached 2 1 := by sorry

alias «GroundTheory».«Heights₂».«Theta».«normCharacter_isAttached» := P2M_GroundTheory_Heights__Theta_normCharacter_isAttached_66ebe878085f
