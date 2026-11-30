-- Prove2me | Theorems.hex_9d.hex_1f.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_cv_ins
-- name    : Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup.cv_ins
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:14:21.901033+00:00
-- url     : https://prove2.me/theorems/9d1fed9d-11a8-5d3d-9b08-66c708ceb41a
-- title:
--   JSetup: cv ins
-- statement:
--   The JSetup construction uses the cv ins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/InsSuccAbove.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/InsSuccAbove.lean#L51-L55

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

theorem Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup.cv_ins (x : Fin m → K) : S.cv (ins i x) = ins i (S.cv x) := by sorry
