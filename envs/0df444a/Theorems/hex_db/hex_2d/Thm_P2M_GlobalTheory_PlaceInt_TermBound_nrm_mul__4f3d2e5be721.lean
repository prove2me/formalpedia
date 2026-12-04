-- Prove2me | Theorems.hex_db.hex_2d.Thm_P2M_GlobalTheory_PlaceInt_TermBound_nrm_mul__4f3d2e5be721
-- name    : P2M_GlobalTheory_PlaceInt_TermBound_nrm_mul__4f3d2e5be721
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:59:49.4435+00:00
-- url     : https://prove2.me/theorems/db2d1935-15a8-5977-ad90-eaa55d7c877f
-- title:
--   P2 M Global Theory Place Int Term Bound nrm mul  4f3d2e5be721: P2 M Global Theory Place Int Term Bound nrm mul  4f3d2e5be721
-- statement:
--   The P2 M Global Theory Place Int Term Bound nrm mul  4f3d2e5be721 construction uses the P2 M Global Theory Place Int Term Bound nrm mul  4f3d2e5be721 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/HarmonicValueTranslatedProductValuationBound.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/HarmonicValueTranslatedProductValuationBound.lean#L36-L38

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

theorem P2M_GlobalTheory_PlaceInt_TermBound_nrm_mul__4f3d2e5be721 (Dw : Datum H) (c : Coeff l) (w : (E →+* ℂ) × ℕ → ℕ) (α β : 𝓞 E) :
    nrm Dw c w (α * β) = nrm Dw c w α * nrm Dw c w β := by sorry

alias «GlobalTheory».«PlaceInt».«TermBound».«nrm_mul'» := P2M_GlobalTheory_PlaceInt_TermBound_nrm_mul__4f3d2e5be721
