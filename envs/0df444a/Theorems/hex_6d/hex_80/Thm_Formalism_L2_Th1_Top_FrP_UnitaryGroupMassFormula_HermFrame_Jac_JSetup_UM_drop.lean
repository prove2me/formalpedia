-- Prove2me | Theorems.hex_6d.hex_80.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_UM_drop
-- name    : Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup.UM_drop
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:17:34.608597+00:00
-- url     : https://prove2.me/theorems/6d80ec9a-5fb9-4e11-a1bd-269b38d916f7
-- title:
--   JSetup: UM drop
-- statement:
--   The JSetup construction uses the UM drop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/InsSuccAbove.lean#L100-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/InsSuccAbove.lean#L100-L141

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
variable {m : ℕ} (i : Fin (m + 1))

theorem Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup.UM_drop {G : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {a : Fin (m + 1) → K} (hU : S.UM G)
    (ha : S.IntV a) (hai : ¬ S.NU (a i)) (hGa : G *ᵥ a = 0) (haG : S.cv a ᵥ* G = 0) :
    S.UM (G.submatrix i.succAbove i.succAbove) := by sorry
