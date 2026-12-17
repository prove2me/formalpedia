-- Prove2me | Theorems.hex_bf.hex_f3.Thm_GlobalTheory_T_exists_pos_rat_multiple_of_pos_real_multiple_intForm
-- name    : GlobalTheory.T.exists_pos_rat_multiple_of_pos_real_multiple_intForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:55:01.269614+00:00
-- url     : https://prove2.me/theorems/bff33c14-ca9d-5e99-a79f-d89e069bafcb
-- title:
--   T: exists pos rat multiple of pos real multiple int Form
-- statement:
--   The T construction uses the exists pos rat multiple of pos real multiple int Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPosRatMultipleOfPosRealMultipleIntFormStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPosRatMultipleOfPosRealMultipleIntFormStatement.lean#L6-L8

import Mathlib
import Definitions.hex_93.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPosRatMultipleOfPosRealMultipleIntForm
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_e1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPosRatMultipleOfPosRealMultipleIntFormStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_pos_rat_multiple_of_pos_real_multiple_intForm : ∀ {X : Type} [AddCommGroup X] (x y : LinearMap.BilinForm ℤ X) (d : ℝ), 0 < d → y ≠ 0 → toReal x = d • toReal y →
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (a : ℤ) • x = (b : ℤ) • y := by sorry
