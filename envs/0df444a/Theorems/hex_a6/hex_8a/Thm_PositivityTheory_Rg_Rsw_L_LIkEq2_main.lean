-- Prove2me | Theorems.hex_a6.hex_8a.Thm_PositivityTheory_Rg_Rsw_L_LIkEq2_main
-- name    : PositivityTheory.Rg.Rsw.L.LIkEq2.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T21:48:46.859841+00:00
-- url     : https://prove2.me/theorems/a68af043-63cc-5c3c-82d6-4817a064474d
-- title:
--   LIk Eq2: main
-- statement:
--   The LIk Eq2 construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ProjKComm.lean#L48-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ProjKComm.lean#L48-L93

import Definitions.hex_f5.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LIkSch
import Definitions.hex_88.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaMajorantAverageIdentity
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_f3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumDoubledOfSchrodingerFormulas
import Definitions.hex_de.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompactAverageProjectionThetaSchrodingerStatement
import Definitions.hex_c2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IkedaMapSchrodingerPartialIntegralStatement
import Definitions.hex_e3.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerThetaEqSchwartzBruhatStatement
import Definitions.hex_7d.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ProjKComm
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_a5.hex_03.Thm_GlobalTheory_AbelianSumIdentityFirst_main
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CardQuotientPow_main
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_ec.hex_f1.Thm_GlobalTheory_FJZero_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_e4.hex_b7.Thm_GlobalTheory_KeyLemmaTwo_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_80.hex_45.Thm_GlobalTheory_LeviScalar_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_18.hex_aa.Thm_GlobalTheory_MatrixEntryBound_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_e3.hex_c1.Thm_GlobalTheory_NatMulMem_main
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_ca.hex_a2.Thm_GlobalTheory_QuotientCardinality_main
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_41.hex_2c.Thm_GlobalTheory_StdUnn_WeylStd_main
import Theorems.hex_1a.hex_44.Thm_GlobalTheory_TowerRestrictScalar_main
import Theorems.hex_b1.hex_96.Thm_GlobalTheory_UnRep_StdInhab_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_9f.hex_56.Thm_GlobalTheory_WMove_main
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_41.hex_5e.Thm_PI_IntAdCpctOpenWork_main
import Theorems.hex_8a.hex_6c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_main
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS GlobalTheory.RegSW GlobalTheory.IkedaK
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LIkEq2

theorem PositivityTheory.Rg.Rsw.L.LIkEq2.main (D : D7) (A : HSp D) (t : ℕ) (B W : HSp D) (d : HypDec B W t) (ψ : AddChar (AF D.host.F) ℂ)
    (hψ : IsCharAF D.host.F ψ) (χ : (AE D)ˣ →* Circle) (hχ : IsHeckeChar D χ) (hη : ResEta D χ W.rank) (hηB : ResEta D χ B.rank)
    (θ : InfFam D) (hθ : IsInfFam θ) (μB : Measure (Mx D B.rank A.rank)) (μW : Measure (Mx D W.rank A.rank)) 𝓕B 𝓕W
    (hμB : IsCovolOne (ratMx D B.rank A.rank) μB 𝓕B) (hμW : IsCovolOne (ratMx D W.rank A.rank) μW 𝓕W)
    (ωB : G D A.rank →* Module.End ℂ (schwartzA θ B.rank A.rank)) (ωW : G D A.rank →* Module.End ℂ (schwartzA θ W.rank A.rank))
    (hB : IsWeilSch ψ χ θ B μB ωB) (hW : IsWeilSch ψ χ θ W μW ωW) (I : IkD d A.rank) (Φ : schwartzA θ B.rank A.rank)
    (Ψ : schwartzA θ W.rank A.rank) (hΨ : Ψ.1 = ikp I Φ.1) (g : G D A.rank) : (ωW g Ψ).1 = ikp I (ωB g Φ).1 := by sorry
