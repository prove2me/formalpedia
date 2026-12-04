-- Prove2me | Theorems.hex_a2.hex_6b.Thm_GlobalTheory_ThetaBound_nrm_ne_zero
-- name    : GlobalTheory.ThetaBound.nrm_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:37:26.369782+00:00
-- url     : https://prove2.me/theorems/a26b5408-acc8-58aa-90f1-b1e011b74a19
-- title:
--   Theta Bound: nrm ne zero
-- statement:
--   The Theta Bound construction uses the nrm ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ThetaGeneratorPlaceValuationBound.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ThetaGeneratorPlaceValuationBound.lean#L43-L45

import Mathlib
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_de.hex_31.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValuationLowerBoundHostFieldAllPlacesStatement
import Definitions.hex_5c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsExtAllModelsUniformised
import Definitions.hex_81.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueTranslatedProductValuationBoundStatement
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumSupportCMul
import Definitions.hex_0f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsThetaValData
import Definitions.hex_f9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfCastDvd
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_3c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaRuleValueIntegralFramedPointExtensionFieldStatement
import Definitions.hex_ab.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EmbEqOfInPsi
import Definitions.hex_3a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HalfPrincipalAndSplit
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_73.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FFVMap
import Definitions.hex_d9.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SumSingleEmbeddingExtendLe
import Definitions.hex_6d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGeneratorPlaceValuationBound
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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie IsDedekindDomain
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.ThetaBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}

theorem GlobalTheory.ThetaBound.nrm_ne_zero (c : Coeff l) (a : (E →+* ℂ) × ℕ → ℕ) {α : 𝓞 E} (h : α ≠ 0) : nrm Dw c a α ≠ 0 := by sorry
