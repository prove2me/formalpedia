-- Prove2me | Theorems.hex_53.hex_15.Thm_GlobalTheory_PlaceInt_TermBound_totalDegree_of_rowDeg
-- name    : GlobalTheory.PlaceInt.TermBound.totalDegree_of_rowDeg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:43:47.374428+00:00
-- url     : https://prove2.me/theorems/5315807e-a69e-5c89-b42d-b493857eaad7
-- title:
--   Term Bound: total Degree of row Deg
-- statement:
--   The Term Bound construction uses the total Degree of row Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/HarmonicValueTranslatedProductValuationBound.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/HarmonicValueTranslatedProductValuationBound.lean#L20-L31

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ReachedSectionRegularOnIntegralModelStatement
import Definitions.hex_87.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBoundStatement
import Definitions.hex_47.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueChainRuleNormalizedPullbackStatement
import Definitions.hex_83.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RegularSectionIntegralGermUniqueScaleStatement
import Definitions.hex_6b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MixedTranslatePullbackEqReachedSectionStatement
import Definitions.hex_2c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueIntegralPointEqValueOnBiextensionCoStatement
import Definitions.hex_36.hex_53.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueTranslatedProductValuationBound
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
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.TermBound

theorem GlobalTheory.PlaceInt.TermBound.totalDegree_of_rowDeg {T : Type} [Fintype T] (r : T → ℕ) (n : ℕ) (k : Type) [Field k] (a : T → ℕ → ℕ)
    (P : MvPolynomial (Letter T r n) k) (hP : RowDeg r n k a P) (h0 : P ≠ 0) :
    P.totalDegree = ∑ σ : T, ∑ i : Fin (r σ), a σ i := by sorry
