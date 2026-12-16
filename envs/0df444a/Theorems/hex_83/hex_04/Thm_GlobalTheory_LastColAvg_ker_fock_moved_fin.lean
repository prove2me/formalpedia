-- Prove2me | Theorems.hex_83.hex_04.Thm_GlobalTheory_LastColAvg_ker_fock_moved_fin
-- name    : GlobalTheory.LastColAvg.ker_fock_moved_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:35:03.023102+00:00
-- url     : https://prove2.me/theorems/83044be0-64e6-589e-9bd6-0e15ade07c4f
-- title:
--   Last Col Avg: ker fock moved fin
-- statement:
--   The Last Col Avg construction uses the ker fock moved fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LastColumnArrowRealAverageFunctional.lean#L65-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LastColumnArrowRealAverageFunctional.lean#L65-L87

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodular
import Definitions.hex_3c.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ClassFunctionSumIntegral
import Definitions.hex_45.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousReGLSymm
import Definitions.hex_56.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfOfMulFinOf
import Definitions.hex_a2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KerFockMovedReal
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_16.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KerMovedVec
import Definitions.hex_84.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGridCharactersArchExponentsGapGtRank
import Definitions.hex_7f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockFrameChangeLastColumnDefinitePairStatement
import Definitions.hex_a2.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactPairRealAverageFockEqJetOperatorStatement
import Definitions.hex_59.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastColumnArrowRealAverageFunctional
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.DefStep
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsOpenCompactLevel)
open GlobalTheory.FockReal MvPolynomial
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.Grid
noncomputable section
open GlobalTheory GlobalTheory.LastColAvg

theorem GlobalTheory.LastColAvg.ker_fock_moved_fin : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T} (S : GridChoice W U) {μ0 : T},
    L.Is μ0 → ∀ (i : ℕ), i < D.R.m → ∀ (t : T), t ∈ U → ∀ (d : FinDatum G t (.chi i D.R.m)), S.Z.HasVec d →
    ∀ (P : PolF D (G.pT (.chi i D.R.m : Pair T)).rank (G.pS (.chi i D.R.m : Pair T)).rank) (x : GA D (G.V (.grid i D.R.m))) (y : GA D (G.V (.grid (i + 1) D.R.m))),
    W.ker (.chi i D.R.m) (W.fock (.chi i D.R.m) (movedVec t S d) P) x y =
      W.ker (.chi i D.R.m) (W.fock (.chi i D.R.m) (S.Z.vec d) P) (x * (S.N.u (.grid i D.R.m)).1) (y * (S.N.u (.grid (i + 1) D.R.m)).1) := by sorry
