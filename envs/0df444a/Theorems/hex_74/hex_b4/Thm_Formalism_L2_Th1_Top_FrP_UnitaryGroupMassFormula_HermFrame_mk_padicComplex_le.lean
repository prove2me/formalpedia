-- Prove2me | Theorems.hex_74.hex_b4.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_mk_padicComplex_le
-- name    : Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.mk_padicComplex_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:09:08.150058+00:00
-- url     : https://prove2.me/theorems/74b4d949-f648-47e4-b9c7-2a70cae79454
-- title:
--   Herm Frame: mk padic Complex le
-- statement:
--   The Herm Frame construction uses the mk padic Complex le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/MkLeOfDenseRange.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/MkLeOfDenseRange.lean#L41-L45

import Definitions.hex_58.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_IsUnitaryK
import Definitions.hex_8b.hex_9a.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_MkLeOfDenseRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Cardinal
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame

theorem Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.mk_padicComplex_le (p : ℕ) [Fact p.Prime] : #ℂ_[p] ≤ 𝔠 := by sorry
