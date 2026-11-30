-- Prove2me | Theorems.hex_d7.hex_f8.Thm_GlobalTheory_PlaceInt_KerTrace_coeff_one_subst
-- name    : GlobalTheory.PlaceInt.KerTrace.coeff_one_subst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:17:45.84857+00:00
-- url     : https://prove2.me/theorems/d7f8d5f4-541c-5bdf-b85b-6b3e3c633554
-- title:
--   Ker Trace: coeff one subst
-- statement:
--   The Ker Trace construction uses the coeff one subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/JacobianNonzeroSplittingOfProduct.lean#L91-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/JacobianNonzeroSplittingOfProduct.lean#L91-L111

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_50.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_CoeffEqZeroOfMemSpanPow
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPowSpanXLeSpanFormalModuleMatrixStatement
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpecStatement
import Definitions.hex_d5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsFiniteBasisPowerSeriesSubstFiniteColengthStatement
import Definitions.hex_d8.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_InvariantsAndTraceFiniteFreeDomainEndomorphismsStatement
import Definitions.hex_cc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalSeriesDescendsOfSplitKernelInvariantStatement
import Definitions.hex_69.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DetJacobianFormalModuleMatrixEqConstMulUnitStatement
import Definitions.hex_36.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalMatrixKernelFiniteNcardEqRankStatement
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_69.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernelStatement
import Definitions.hex_1c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantDvdTraceOfJacobianFiniteColengthStatement
import Definitions.hex_e3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ImportsTer
import Definitions.hex_0c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_JacobianNonzeroSplittingOfProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.KerTrace

theorem GlobalTheory.PlaceInt.KerTrace.coeff_one_subst {k σ τ : Type} [CommRing k] [Fintype σ] {a : σ → MvPowerSeries τ k}
    (ha : ∀ s, MvPowerSeries.constantCoeff (a s) = 0) (f : MvPowerSeries σ k) (t : τ) :
    MvPowerSeries.coeff (Finsupp.single t 1) (MvPowerSeries.subst a f) =
      ∑ s, MvPowerSeries.coeff (Finsupp.single s 1) f * MvPowerSeries.coeff (Finsupp.single t 1) (a s) := by sorry
