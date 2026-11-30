-- Prove2me | Theorems.hex_89.hex_99.Thm_P2M_GroundTheory_Heights__Heights_not_dvd_pderiv_of_pderiv_ne_zero_d65d2ddc5ff9
-- name    : P2M_GroundTheory_Heights__Heights_not_dvd_pderiv_of_pderiv_ne_zero_d65d2ddc5ff9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:43:52.403415+00:00
-- url     : https://prove2.me/theorems/89990761-9870-53fc-be09-0fca912856a8
-- title:
--   P2 M Ground Theory Heights  Heights not dvd pderiv of pderiv ne zero d65d2ddc5ff9: P2 M Ground Theory Heights  Heights not dvd pderiv of pderiv ne zero d65d2ddc5ff9
-- statement:
--   The P2 M Ground Theory Heights  Heights not dvd pderiv of pderiv ne zero d65d2ddc5ff9 construction uses the P2 M Ground Theory Heights  Heights not dvd pderiv of pderiv ne zero d65d2ddc5ff9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowFormBirationalAlgClosed.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowFormBirationalAlgClosed.lean#L13-L33

import Mathlib
import Definitions.hex_50.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowFormBirationalAlgClosed
import Definitions.hex_e0.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_RenameProdMapMul
import Definitions.hex_e4.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Assembly
import Definitions.hex_69.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChowFormBirationalAlgClosed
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
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_not_dvd_pderiv_of_pderiv_ne_zero_d65d2ddc5ff9 {F σ : Type*} [Field F] {g : MvPolynomial σ F}
    (hg : g ≠ 0) {i : σ} (hne : pderiv i g ≠ 0) : ¬ g ∣ pderiv i g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«not_dvd_pderiv_of_pderiv_ne_zero» := P2M_GroundTheory_Heights__Heights_not_dvd_pderiv_of_pderiv_ne_zero_d65d2ddc5ff9
