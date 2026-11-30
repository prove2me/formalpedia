-- Prove2me | Theorems.hex_c1.hex_78.Thm_P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup__p_mulVec_self_e8e7201cacd7
-- name    : P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup__p_mulVec_self_e8e7201cacd7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:20:09.83609+00:00
-- url     : https://prove2.me/theorems/c178e6fb-30b5-48e9-8134-3fb31fc6b6fc
-- title:
--   P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Jac JSetup  p mul Vec self e8e7201cacd7: P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Jac JSetup  p mul Vec
-- statement:
--   The P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Jac JSetup  p mul Vec self e8e7201cacd7 construction uses the P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Jac JSetup  p mul Vec self e8e7201cacd7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/HfSelfProj.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/HfSelfProj.lean#L47-L48

import Definitions.hex_d4.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_ExistsUnitVec
import Definitions.hex_4b.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_HfSelfProj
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
variable {Γ : Matrix ι ι K} {a : ι → K}

theorem P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup__p_mulVec_self_e8e7201cacd7 (haa : S.hf Γ a a = 1) : S.Γp Γ a *ᵥ a = 0 := by sorry

alias «Formalism».«L2».«Th1».«Top».«FrP».«UnitaryGroupMassFormula».«HermFrame».«Jac».«JSetup».«Γp_mulVec_self» := P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup__p_mulVec_self_e8e7201cacd7
