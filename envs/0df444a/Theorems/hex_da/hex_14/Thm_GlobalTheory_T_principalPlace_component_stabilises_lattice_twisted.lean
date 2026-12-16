-- Prove2me | Theorems.hex_da.hex_14.Thm_GlobalTheory_T_principalPlace_component_stabilises_lattice_twisted
-- name    : GlobalTheory.T.principalPlace_component_stabilises_lattice_twisted
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:10:38.355482+00:00
-- url     : https://prove2.me/theorems/da1406cc-c208-56c7-b8e7-cef91918e3e9
-- title:
--   T: principal Place component stabilises lattice twisted
-- statement:
--   The T construction uses the principal Place component stabilises lattice twisted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PrincipalPlaceComponentStabilisesLatticeTwistedStatement.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PrincipalPlaceComponentStabilisesLatticeTwistedStatement.lean#L47-L48

import Mathlib
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrincipalPlaceComponentStabilisesLatticeTwisted
import Mathlib
import Definitions.hex_b7.hex_17.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsLevMeas
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_91.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFixAndKillThetaOffSupportMoveStatement
import Definitions.hex_cd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectorsStatement
import Definitions.hex_df.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilMatrixCoefficientEqZeroOfHeisenbergRelationsStatement
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_8d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsThetaFunOOfThetaAt
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_b7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NotIsConjPlOfIdemSum
import Definitions.hex_18.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameMatrixWeilPairActionLeftInvStatement
import Definitions.hex_98.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeReductionEqOneOfLocalComponentOneStatement
import Definitions.hex_a0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemFrameStabilizerIffLocalStabilizerStatement
import Definitions.hex_85.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemLevelOfThetaDatumNeZero
import Definitions.hex_af.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralIdempotentMulOfUnitTopBlockReductionsStatement
import Definitions.hex_f3.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualFrameConjIntegralSmulOfIntegralStatement
import Definitions.hex_ff.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentComponentOfGroupElementStatement
import Definitions.hex_e9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteEmbeddingIdempotentPatchInFrameStatement
import Definitions.hex_7a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameIdempotentCutMatrixMemStabiliserReductionStatement
import Definitions.hex_ac.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalProjectionEqOfIdempotentPatchStatement
import Definitions.hex_30.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentSumAddConjIdempotentConjFixedStatement
import Definitions.hex_b0.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdeleTensorComponentIdempotentSumAddConjEqOneStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_89.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelMulArchimedeanMemNhds
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_c9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainLevelProperties
import Definitions.hex_e0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrincipalPlaceComponentStabilisesLatticeTwistedStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_7e.hex_11.Thm_Formalism_FourierDecayAlt_P_A5x7_datum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainTw
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (SplitProj IsProjAt IsIdemOf LiftsChar rdA grpCo frCo gAt)
open GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection (Blocks parahoric datum)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.principalPlace_component_stabilises_lattice_twisted : ∀ (D : D7) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ S.rank) (χ ξ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (e : AE D), IsSelfDualC S ΛS → Formalism.L2.DIV.IsFrame βS ΛS → S.rank ≤ T.rank → IsIdemSum e (L.Pg ∪ L.Q) → L.P.H = ⊥ → ∀ (g : GA D S) (x : WO S T), (fun x : WO S T => if IsHalf e x ∧ IsIntM (frMapO S T βS βT x) then omegaG L χ (fun PP => redM PP (frMapO S T βS βT x)) * omegaQ L.Q L.r ξ 1 (fun PP => redM PP (frMapO S T βS βT x)) else 0) x ≠ 0 → (fun x : WO S T => if IsHalf e x ∧ IsIntM (frMapO S T βS βT x) then omegaG L χ (fun PP => redM PP (frMapO S T βS βT x)) * omegaQ L.Q L.r ξ 1 (fun PP => redM PP (frMapO S T βS βT x)) else 0) (actO S T g 1 x) ≠ 0 → ∀ PP ∈ L.Pg, (∀ PP' ∈ L.Pg ∪ L.Q, PP'.under (𝓞 D.host.F) = PP.under (𝓞 D.host.F) → PP' = PP) → Lev.finE S (gAt S (.inl (PP.under (𝓞 D.host.F))) g) ∈ Formalism.L2.DIV.St βS ∧ Formalism.L2.DIV.redFn βS PP (Lev.finE S (gAt S (.inl (PP.under (𝓞 D.host.F))) g)) ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blkOf L.r L.t) ∧ Formalism.L2.DIV.upperLeftBlock L.hr (Formalism.L2.DIV.redFn βS PP (Lev.finE S (gAt S (.inl (PP.under (𝓞 D.host.F))) g))) = 1 := by sorry
