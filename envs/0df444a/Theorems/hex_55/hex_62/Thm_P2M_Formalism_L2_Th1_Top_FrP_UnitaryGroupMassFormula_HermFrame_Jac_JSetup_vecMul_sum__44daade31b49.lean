-- Prove2me | Theorems.hex_55.hex_62.Thm_P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_vecMul_sum__44daade31b49
-- name    : P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_vecMul_sum__44daade31b49
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:39:02.521892+00:00
-- url     : https://prove2.me/theorems/5562397c-c927-5f82-84e9-e1972444b0a9
-- title:
--   P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Jac JSetup vec Mul sum  44daade31b49: P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Jac JSetup vec Mul sum
-- statement:
--   The P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Jac JSetup vec Mul sum  44daade31b49 construction uses the P2 M Formalism L2 Th1 Top Fr P Unitary Group Mass Formula Herm Frame Jac JSetup vec Mul sum  44daade31b49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/InsSuccAbove.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/InsSuccAbove.lean#L19-L24

import Definitions.hex_4b.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_HfSelfProj
import Definitions.hex_39.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_InsSuccAbove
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

theorem P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_vecMul_sum__44daade31b49 {ι κ : Type*} [Fintype ι] (s : Finset κ) (A : κ → Matrix ι ι K) (x : ι → K) :
    x ᵥ* (∑ c ∈ s, A c) = ∑ c ∈ s, x ᵥ* A c := by sorry

alias «Formalism».«L2».«Th1».«Top».«FrP».«UnitaryGroupMassFormula».«HermFrame».«Jac».«JSetup».«vecMul_sum'» := P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_vecMul_sum__44daade31b49
