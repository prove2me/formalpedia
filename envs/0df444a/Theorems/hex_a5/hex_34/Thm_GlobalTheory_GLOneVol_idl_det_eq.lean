-- Prove2me | Theorems.hex_a5.hex_34.Thm_GlobalTheory_GLOneVol_idl_det_eq
-- name    : GlobalTheory.GLOneVol.idl_det_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T08:44:31.209989+00:00
-- url     : https://prove2.me/theorems/a5347e8d-ed8d-5e40-a2f6-a77da704a751
-- title:
--   GLOne Vol: idl det eq
-- statement:
--   The GLOne Vol construction uses the idl det eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogTensorIdeleAbsDetExpScalarCentreEqMul.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogTensorIdeleAbsDetExpScalarCentreEqMul.lean#L24-L29

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_d4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeCommonAdelicFixatorOfColumnsStatement
import Definitions.hex_3b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeNeTopOfContinuousMulEquivSubgroup
import Definitions.hex_7d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteTopologyLatR
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_39.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousSplitCentre
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralBoundLtTop
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_d8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogTensorIdeleAbsDetExpScalarCentreEqMul
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT bc)
noncomputable section
open GlobalTheory GlobalTheory.GLOneVol
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele GlobalTheory.IdeleCovolume GlobalTheory.OneRep.SplitTwist
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.GLOneVol.idl_det_eq (k : ℕ) (g : GL (Fin k) (AF F ⊗[F] E)) :
    GlobalTheory.TateConv.idl F E (Matrix.GeneralLinearGroup.det g) = Matrix.GeneralLinearGroup.det (glTens F E k g) := by sorry
