-- Prove2me | Theorems.hex_69.hex_e0.Thm_GlobalTheory_DomThird_exists_normal_dominating
-- name    : GlobalTheory.DomThird.exists_normal_dominating
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:04:08.88168+00:00
-- url     : https://prove2.me/theorems/69e014f7-8b5a-558c-83df-8af174981646
-- title:
--   Dom Third: exists normal dominating
-- statement:
--   The Dom Third construction uses the exists normal dominating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalCommonRefinementModels.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalCommonRefinementModels.lean#L13-L29

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_9e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalizationRelativeDimZeroStatement
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelProductClosedImmersionStatement
import Definitions.hex_33.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeDimClosedImmersionProductStatement
import Definitions.hex_d8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalCommonRefinementModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory GlobalTheory.DomThird

theorem GlobalTheory.DomThird.exists_normal_dominating : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B B₁ B₂ : GlobalTheory.Vert.Model O) (f₁ : GlobalTheory.Vert.Model.Hom B₁ B) (f₂ : GlobalTheory.Vert.Model.Hom B₂ B), f₁.relDim = 0 → f₂.relDim = 0 → ∃ (B₃ : GlobalTheory.Vert.Model O) (h₁ : GlobalTheory.Vert.Model.Hom B₃ B₁) (h₂ : GlobalTheory.Vert.Model.Hom B₃ B₂), GlobalTheory.IsNormalScheme B₃.X ∧ h₁.relDim = 0 ∧ h₂.relDim = 0 ∧ h₁.f ≫ f₁.f = h₂.f ≫ f₂.f := by sorry
