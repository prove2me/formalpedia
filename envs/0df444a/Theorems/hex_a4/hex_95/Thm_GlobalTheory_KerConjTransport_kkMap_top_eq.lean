-- Prove2me | Theorems.hex_a4.hex_95.Thm_GlobalTheory_KerConjTransport_kkMap_top_eq
-- name    : GlobalTheory.KerConjTransport.kkMap_top_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:12:24.880727+00:00
-- url     : https://prove2.me/theorems/a4959853-5f0e-5e9f-9a21-bc7a217f03c7
-- title:
--   Ker Conj Transport: kk Map top eq
-- statement:
--   The Ker Conj Transport construction uses the kk Map top eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefficientModelTopClassesMap.lean#L28-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefficientModelTopClassesMap.lean#L28-L52

import Mathlib
import Definitions.hex_94.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbLLMem
import Definitions.hex_8d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntAt
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_fd.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeriesStatement
import Definitions.hex_f4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaNormBoundHypothesesSatisfiedStatement
import Definitions.hex_b2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeUnitNormSqNonneg
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_1a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTorsionTranslateCombinationEntireGaussianGro
import Definitions.hex_d4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaVacuaConjugatesCmPoints
import Definitions.hex_59.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacEqJets
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Definitions.hex_84.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorCharacterScaledTableStatement
import Definitions.hex_61.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorRationalFormConjEqConjTableStatement
import Definitions.hex_21.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicNumbersExtensionCurveFieldConjLatStatement
import Definitions.hex_b0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCombinationJetsAlgebraicConjEqConjSeriesStatement
import Definitions.hex_59.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientModelTopClassesMap
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_97.hex_0b.Thm_GlobalTheory_GalTheta_Period_period
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_c4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_small
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_e2.hex_89.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_prod
import Theorems.hex_fa.hex_72.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_prod
import Theorems.hex_0c.hex_7b.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_prod
import Theorems.hex_42.hex_c3.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_prod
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.SumSize GlobalTheory.KerConjMean
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KerConjTransport

theorem GlobalTheory.KerConjTransport.kkMap_top_eq {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
    {N : Std G U} (Z : Normal W N) (t : T) (j : ℕ) (d : FinDatum G t (.top t j)) (x : FinPt G (Pair.top t j).small)
    (y : FinPt G (Pair.top t j).big) (Hf : VC D (G.pS (Pair.top t j)).rank (G.pT (Pair.top t j)).rank → ℂ)
    (hJ : Formalism.L2.Ker.JetInVV ℂ (wt G (Pair.top t j).small) (wt G (Pair.top t j).big) (nuEnd G (.top t j)))
    (hper : ∀ τ : D.what₂.Tau, period Z.δ τ ≠ 0)
    (hjet : ∀ mon, jetTab W N.frC (.top t j) (Z.vec d) (x * N.u _) (y * N.u _) mon = Z.c0 (.top t j) * opp (.top t j : Pair T)
       (((mon.mapDomain (fvar G (.top t j))).prod fun v e => period Z.δ v.1 ^ e) *
         GL3Theta.applyAt0 D (MvPolynomial.monomial (mon.mapDomain (fvar G (.top t j))) 1) Hf)) :
    Z.kkMap 1 d x y = Formalism.L2.Ker.jetOp (wt G (Pair.top t j).small) (wt G (Pair.top t j).big)
      (fun m => GL3Theta.applyAt0 D (MvPolynomial.monomial m 1) Hf) (nuEnd G (.top t j)) := by sorry
