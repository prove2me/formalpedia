-- Prove2me | Theorems.hex_b2.hex_c3.Thm_GlobalTheory_SmVec_GelfScalar_LinAdjOn_add
-- name    : GlobalTheory.SmVec.GelfScalar.LinAdjOn.add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:37:02.250435+00:00
-- url     : https://prove2.me/theorems/b2c324e1-0835-5d9c-a48f-b02ae4c16beb
-- title:
--   Lin Adj On: add
-- statement:
--   The Lin Adj On construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GelfandInvariantActionSmoothVectorsScalar.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GelfandInvariantActionSmoothVectorsScalar.lean#L43-L57

import Mathlib
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslation
import Definitions.hex_9e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandInvariantActionCommuteUnitaryRepSmoothStatement
import Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurInnerEqPairClosableNormInvariantStatement
import Definitions.hex_3e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandInvariantActionSmoothVectorsScalar
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix Filter
open scoped TensorProduct ContDiff InnerProductSpace Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SmVec GlobalTheory.SmVec.GelfScalar
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {D : Submodule ℂ H}

theorem GlobalTheory.SmVec.GelfScalar.LinAdjOn.add {f g : H → H} (hf : LinAdjOn D f) (hg : LinAdjOn D g) : LinAdjOn D fun w => f w + g w := by sorry
