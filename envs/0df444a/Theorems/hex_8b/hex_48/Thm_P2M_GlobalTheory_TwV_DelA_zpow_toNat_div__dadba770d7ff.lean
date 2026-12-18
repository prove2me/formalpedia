-- Prove2me | Theorems.hex_8b.hex_48.Thm_P2M_GlobalTheory_TwV_DelA_zpow_toNat_div__dadba770d7ff
-- name    : P2M_GlobalTheory_TwV_DelA_zpow_toNat_div__dadba770d7ff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:05:19.600754+00:00
-- url     : https://prove2.me/theorems/8b48eaa7-e478-56de-9434-5de357166888
-- title:
--   P2 M Global Theory Tw V Del A zpow to Nat div  dadba770d7ff: P2 M Global Theory Tw V Del A zpow to Nat div  dadba770d7ff
-- statement:
--   The P2 M Global Theory Tw V Del A zpow to Nat div  dadba770d7ff construction uses the P2 M Global Theory Tw V Del A zpow to Nat div  dadba770d7ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTupleFrameScalarOddPositionsDet.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTupleFrameScalarOddPositionsDet.lean#L14-L18

import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_c4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryBlockMatricesReadInPlaceFieldStatement
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealPlaceBlockWeightLastEntryConsecutiveLevelsStatement
import Definitions.hex_75.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealisingPolynomialBlockwiseHomogeneousStatement
import Definitions.hex_40.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearChoiceEqRealisingPolynomialStatement
import Definitions.hex_9a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FramePolynomialsWeightRealisedNextLevelStatement
import Definitions.hex_6a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModelPartitionSizeExtensionFirstLastRowsStatement
import Definitions.hex_5d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleFrameScalarOddPositionsDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA

theorem P2M_GlobalTheory_TwV_DelA_zpow_toNat_div__dadba770d7ff {K : Type} [Field K] (x : K) (hx : x ≠ 0) (e : ℤ) :
    x ^ e.toNat * (x ^ (-e).toNat)⁻¹ = x ^ e := by sorry

alias «GlobalTheory».«TwV».«DelA».«zpow_toNat_div'» := P2M_GlobalTheory_TwV_DelA_zpow_toNat_div__dadba770d7ff
