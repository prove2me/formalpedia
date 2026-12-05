-- Prove2me | Theorems.hex_80.hex_0a.Thm_P2M_GlobalTheory_PlaceInt_TermBound_nrm_natCast__8066695fbfa6
-- name    : P2M_GlobalTheory_PlaceInt_TermBound_nrm_natCast__8066695fbfa6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:04:46.188937+00:00
-- url     : https://prove2.me/theorems/800ade62-b06f-5c73-aca4-195ad9093ecb
-- title:
--   P2 M Global Theory Place Int Term Bound nrm nat Cast  8066695fbfa6: P2 M Global Theory Place Int Term Bound nrm nat Cast  8066695fbfa6
-- statement:
--   The P2 M Global Theory Place Int Term Bound nrm nat Cast  8066695fbfa6 construction uses the P2 M Global Theory Place Int Term Bound nrm nat Cast  8066695fbfa6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/HarmonicValueTranslatedProductValuationBound.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/HarmonicValueTranslatedProductValuationBound.lean#L40-L42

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H}

theorem P2M_GlobalTheory_PlaceInt_TermBound_nrm_natCast__8066695fbfa6 (Dw : Datum H) (c : Coeff l) (w : (E →+* ℂ) × ℕ → ℕ) (m : ℕ) :
    nrm Dw c w (m : 𝓞 E) = (m : c.F) ^ (∑ τ : E →+* ℂ, ∑ i : Fin (Dw.mult τ), w (τ, i)) := by sorry

alias «GlobalTheory».«PlaceInt».«TermBound».«nrm_natCast'» := P2M_GlobalTheory_PlaceInt_TermBound_nrm_natCast__8066695fbfa6
