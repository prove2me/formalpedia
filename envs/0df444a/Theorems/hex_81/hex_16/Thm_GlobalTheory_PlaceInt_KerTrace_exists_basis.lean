-- Prove2me | Theorems.hex_81.hex_16.Thm_GlobalTheory_PlaceInt_KerTrace_exists_basis
-- name    : GlobalTheory.PlaceInt.KerTrace.exists_basis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:09:15.642977+00:00
-- url     : https://prove2.me/theorems/8116c4e2-1f74-58b3-83ed-f4d178b1e6c9
-- title:
--   Ker Trace: exists basis
-- statement:
--   The Ker Trace construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/JacobianNonzeroSplittingOfProduct.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/JacobianNonzeroSplittingOfProduct.lean#L27-L36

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0b.hex_12.Thm_Formalism_L2_Pj_FJ_exists_basis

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

theorem GlobalTheory.PlaceInt.KerTrace.exists_basis {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {r : ℕ} (b : Fin r → R)
    (h : ∀ f, ∃! cf : Fin r → A, f = ∑ i, algebraMap A R (cf i) * b i) :
    ∃ e : Module.Basis (Fin r) A R, ∀ i, e i = b i := by sorry
