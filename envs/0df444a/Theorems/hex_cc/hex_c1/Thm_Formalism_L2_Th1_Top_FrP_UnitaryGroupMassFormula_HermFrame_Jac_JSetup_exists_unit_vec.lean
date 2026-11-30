-- Prove2me | Theorems.hex_cc.hex_c1.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_exists_unit_vec
-- name    : Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup.exists_unit_vec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:09:00.965118+00:00
-- url     : https://prove2.me/theorems/ccc1f03f-bb9d-45f9-99cb-11e03805b2e4
-- title:
--   JSetup: exists unit vec
-- statement:
--   The JSetup construction uses the exists unit vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/ExistsUnitVec.lean#L122-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/ExistsUnitVec.lean#L122-L213

import Definitions.hex_47.hex_36.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_LocAbs
import Definitions.hex_d4.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_ExistsUnitVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Matrix
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac
open Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup
variable {K : Type*} [Field K] (S : JSetup K)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup.exists_unit_vec {Γ : Matrix ι ι K} (hΓ : S.IntM Γ) (hH : S.Herm Γ) (hU : S.UM Γ) (h0 : Γ ≠ 0) :
    ∃ (a : ι → K) (i : ι), S.IntV a ∧ ¬ S.NU (a i) ∧ S.hf Γ a a = 1 := by sorry
