-- Prove2me | Theorems.hex_89.hex_fb.Thm_GlobalTheory_ThetaFamily_span_eq_spanIn
-- name    : GlobalTheory.ThetaFamily.span_eq_spanIn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:45:04.100175+00:00
-- url     : https://prove2.me/theorems/89fb328b-435b-5d38-a3be-c2d5939e996f
-- title:
--   Theta Family: span eq span In
-- statement:
--   The Theta Family construction uses the span eq span In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsShortFiniteGeneratorsThetaLattice.lean#L25-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsShortFiniteGeneratorsThetaLattice.lean#L25-L50

import Mathlib
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_e2.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_TorusFrame
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_b1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupBoundsLeGeneratorConstantMulSizeStatement
import Definitions.hex_42.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsReducedIntegralBasisHarmonicPolynomialsStatement
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardLatticeQuotientHalfLevelStatement
import Definitions.hex_be.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRulesLinearAndLevelCongruenceStatement
import Definitions.hex_67.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogSupNormThetaGeneratorLeStatement
import Definitions.hex_a1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortFiniteGeneratorsThetaLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFamily
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.L2.Pj GlobalTheory.RunIn ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.ThetaFamily.span_eq_spanIn {D : D7} {K : Type} [Field K] [NumberField K] {R : ℕ → Type} [∀ j, CommRing (R j)]
    [∀ j, Algebra K (R j)] [∀ j, Algebra (𝓞 K) (R j)] [∀ j, IsScalarTower (𝓞 K) K (R j)]
    (C : ∀ j, WeightFamilies.Wt D j → Submodule K (R j)) (j : ℕ) (w : WeightFamilies.Wt D j) (s : Set (R j)) {ι : Type}
    (g : ι → cutR C j w) (hg : ∀ i, (g i : R j) ∈ s)
    (hs : ∀ f ∈ s, f ∈ AddSubgroup.closure (Set.range fun i => (g i : R j))) :
    Submodule.span (𝓞 K) (Set.range g) = spanIn C j w s := by sorry
