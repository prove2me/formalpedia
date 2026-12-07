-- Prove2me | Theorems.hex_7c.hex_dd.Thm_GlobalTheory_HSShort_flatAt_of_simpleAt
-- name    : GlobalTheory.HSShort.flatAt_of_simpleAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:27:32.257367+00:00
-- url     : https://prove2.me/theorems/7cdd9dfc-2bc8-5355-b25c-133a97b2f041
-- title:
--   HSShort: flat At of simple At
-- statement:
--   The HSShort construction uses the flat At of simple At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertSamuelFiltrationAtGoodSections.lean#L27-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertSamuelFiltrationAtGoodSections.lean#L27-L76

import Mathlib
import Definitions.hex_c7.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InclEquiv
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_52.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubPtsIffOfToBaseEq
import Definitions.hex_e3.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefBigBaseChange
import Definitions.hex_24.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifyStatement
import Definitions.hex_c0.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FilMonoOfKerRes
import Definitions.hex_19.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedSectionChartCoords
import Definitions.hex_2c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefBigSecondBaseChange
import Definitions.hex_7a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordinatesSpecialisedFormProdLinearFormsStatement
import Definitions.hex_6e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelSectionShiftCommSingleMonomialStatement
import Definitions.hex_c6.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelSectionBaseChangePropertiesStatement
import Definitions.hex_9c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelDegreeZeroResiduesRangeEqTopStatement
import Definitions.hex_16.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotFilTotSymKer
import Definitions.hex_f0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelFiltrationSymbolMonomialProductStatement
import Definitions.hex_0f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelVanishingFiltrationDeepestStepSpanStatement
import Definitions.hex_66.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelFiltrationAtGoodSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open GlobalTheory.HSShort GlobalTheory.HSChoice MvPolynomial
open GlobalTheory GlobalTheory.HSShort

theorem GlobalTheory.HSShort.flatAt_of_simpleAt : Quoted → ∀ (F : Type) [Field F] [NumberField F] (X : Data F) (Λ₀ : ℝ), GeoHyp X Λ₀ →
    ∀ (δ : ℕ) (f : MvPolynomial (Fin (X.D + 1) × Fin X.N) F) (Q : MvPolynomial (Fin X.D × Fin X.N) F),
      (∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (s : Fin X.D → Fin X.N → E),
        aeval (fun p : Fin X.D × Fin X.N => s p.1 p.2) Q ≠ 0 → SimpleAt X.toTuple δ f E s) →
      ∀ s : Fin X.D → Fin X.N → F, eval (fun p : Fin X.D × Fin X.N => s p.1 p.2) Q ≠ 0 → (sysOf X Λ₀).FlatAt δ f s := by sorry
