-- Prove2me | Theorems.hex_97.hex_f6.Thm_GlobalTheory_T_differentiable_theta_local_sum
-- name    : GlobalTheory.T.differentiable_theta_local_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:20:22.465243+00:00
-- url     : https://prove2.me/theorems/97f6953d-15fc-51f0-8de1-133987c87da1
-- title:
--   T: differentiable theta local sum
-- statement:
--   The T construction uses the differentiable theta local sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DifferentiableThetaLocalSum.lean#L572-L583
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DifferentiableThetaLocalSum.lean#L572-L583

import Mathlib
import Definitions.hex_f2.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitOff
import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_53.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetKapIff
import Definitions.hex_c9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitScalarFourier
import Definitions.hex_43.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EntireEqOfMonomialDerivationsAtZeroEq
import Definitions.hex_0e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumVectorMovedPairStatement
import Definitions.hex_7f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumRealRestrictionGaussianEntireStatement
import Definitions.hex_b8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockMonomialAtOriginGaussianEntireOrthonormalStatement
import Definitions.hex_86.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumRealPlacesFockVacuumCharacterStatement
import Definitions.hex_95.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQuaStatement
import Definitions.hex_24.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemPrimeOf
import Definitions.hex_89.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplittingHeckeCharExistsArchimedeanExponent
import Definitions.hex_ec.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveRationalInvariant
import Definitions.hex_97.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumCharacterPositiveDefiniteSource
import Definitions.hex_ec.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterInfinityExponentGroupLaws
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableThetaLocalSum
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_1f.hex_b4.Thm_Formalism_FourierDecayAlt_P_A6x4_small
import Theorems.hex_8a.hex_06.Thm_Formalism_FourierDecayAlt_P_A6x7_big
import Theorems.hex_1f.hex_74.Thm_Formalism_FourierDecayAlt_P_A6x7_small
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b2.hex_0c.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_small
import Theorems.hex_c4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_small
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
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
open GlobalTheory.RatMoveJets

theorem GlobalTheory.T.differentiable_theta_local_sum : GlobalTheory.FunPr.Hypotheses₂ → (∀ D, GlobalTheory.NormSum.Inp D) → ∀ {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type}
    {A : FamIn D.what₂.LL Γ Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
    (ch : Choice R), ch.Is → ∀ (p : Pair T), DefPair D.R.m p → ∀ (x : FinPt ch.G p.small) (y : FinPt ch.G p.big)
    (Θ : VC D (ch.G.pS p).rank (ch.G.pT p).rank → ℂ), Differentiable ℂ Θ → GlobalTheory.RatMoveJets.JetTh ch p x y Θ →
    ∀ (r : FinPt ch.G p.small) (r' : FinPt ch.G p.big) (U : Matrix.unitaryGroup (Fin (ch.G.V p.small).rank) D.host.E)
      (U' : Matrix.unitaryGroup (Fin (ch.G.V p.big).rank) D.host.E),
    GlobalTheory.RatMoveJets.RatCoord _ (ch.S.N.fr p.small) r U → GlobalTheory.RatMoveJets.RatCoord _ (ch.S.N.fr p.big) r' U' →
    ∃ ε : ℂ, Mod1All ε ∧ (∀ (q : ℕ) [Fact q.Prime],
        EqAt D q (GlobalTheory.SumSize.latAt ch.S.toGridChoice p.small x) (stdL D _) → EqAt D q (GlobalTheory.SumSize.latAt ch.S.toGridChoice p.big y) (stdL D _) →
        EqAt D q (GlobalTheory.SumSize.latAt ch.S.toGridChoice p.small (r * x)) (stdL D _) → EqAt D q (GlobalTheory.SumSize.latAt ch.S.toGridChoice p.big (r' * y)) (stdL D _) →
        GlobalTheory.MovedKappaEx.UnitAt q ε) ∧
      GlobalTheory.RatMoveJets.JetTh ch p (r * x) (r' * y) (fun z => ε * Θ (Formalism.L2.KerInert.tPull D (tor0 D D.host.ccK ch.S.Z.δ) (GlobalTheory.RatMoveJets.srcU p U U').1 (GlobalTheory.RatMoveJets.tgtU p U U').1 z)) := by sorry
