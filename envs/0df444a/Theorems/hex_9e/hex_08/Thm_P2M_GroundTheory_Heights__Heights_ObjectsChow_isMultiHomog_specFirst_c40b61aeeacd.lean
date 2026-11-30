-- Prove2me | Theorems.hex_9e.hex_08.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_specFirst_c40b61aeeacd
-- name    : P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_specFirst_c40b61aeeacd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:49:11.115187+00:00
-- url     : https://prove2.me/theorems/9e080097-eed7-5af1-8c39-29c15077965b
-- title:
--   P2 M Ground Theory Heights  Heights Objects Chow is Multi Homog spec First c40b61aeeacd: P2 M Ground Theory Heights  Heights Objects Chow is Multi Homog spec First c40b61aeeacd
-- statement:
--   The P2 M Ground Theory Heights  Heights Objects Chow is Multi Homog spec First c40b61aeeacd construction uses the P2 M Ground Theory Heights  Heights Objects Chow is Multi Homog spec First c40b61aeeacd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowDegreeSection.lean#L33-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowDegreeSection.lean#L33-L51

import Mathlib
import Definitions.hex_7f.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeSection
import Definitions.hex_ca.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PIntChowFormExists
import Definitions.hex_f3.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ChowDegree
import Definitions.hex_ac.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PChowFormHomog
import Definitions.hex_28.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChowDegreeSection
import Theorems.hex_bc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_IsMultiHomog_specFirst_e9679426b5b5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open MvPolynomial

theorem P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_specFirst_c40b61aeeacd {R : Type*} [CommSemiring R] {k n δ : ℕ}
    {f : MvPolynomial (Fin (k + 1) × Fin n) R} (u : Fin n → R) (hf : IsMultiHomog δ f) :
    IsMultiHomog δ (specFirst f u) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ObjectsChow».«isMultiHomog_specFirst» := P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_specFirst_c40b61aeeacd
