-- Prove2me | Theorems.hex_8e.hex_49.Thm_MainStatements_WeightKernel_RegInt_coset_sum
-- name    : MainStatements.WeightKernel.RegInt.coset_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T03:21:29.951046+00:00
-- url     : https://prove2.me/theorems/8e493ba1-22dc-5945-b508-20c3dca59a6f
-- title:
--   Reg Int: coset sum
-- statement:
--   The Reg Int construction uses the coset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/ContinuousClassKernel.lean#L111-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/ContinuousClassKernel.lean#L111-L169

import Mathlib
import Definitions.hex_d8.hex_d9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_RegularClassTraces_RegClassFin
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_d7.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelOfCore
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_67.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IwahoriSubgroup
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
import Definitions.hex_16.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableDescendOfCover
import Definitions.hex_cf.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelCompactTranslateBound
import Definitions.hex_3c.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoFrameFirstCols
import Definitions.hex_30.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLatticePointsInSiegelSetBoundStatement
import Definitions.hex_e4.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSemisimpleConjugateUnipotentTranslateStatement
import Definitions.hex_5e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemParabolicOfFlagPreservingStatement
import Definitions.hex_ac.hex_4e.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_DecayFinal
import Definitions.hex_8b.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeIntegralFiniteLargeExponentStatement
import Definitions.hex_ff.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ContinuousClassKernel
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open Matrix
open scoped Pointwise
noncomputable section
open GlobalTheory.CompanionTheory.RegInt
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.RegInt
variable {D : D7} {V : HSp D} {r : ℕ}

theorem MainStatements.WeightKernel.RegInt.coset_sum {G : Type} [Group G] (N : Subgroup G) (Cl : Set G) (h : G → ℂ) {β : ℝ} (hβ : 0 ≤ β) {κ : ℝ}
    (hfin : (Function.support h ∩ Cl).Finite) (hcard : (((Function.support h ∩ Cl).ncard : ℕ) : ℝ) ≤ κ)
    (h1 : ∀ δ ∈ Cl, h δ ≠ 0 → ∀ ν ∈ N, δ * ν ∈ Cl)
    (h3 : ∀ δ ∈ Cl, h δ ≠ 0 → ‖∑' ν : N, h (δ * ν)‖ ≤ β) :
    ‖∑' δ : Cl, h δ‖ ≤ κ * β := by sorry
