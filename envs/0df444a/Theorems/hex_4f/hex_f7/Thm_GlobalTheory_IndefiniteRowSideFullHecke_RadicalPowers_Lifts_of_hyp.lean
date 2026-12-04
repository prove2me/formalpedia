-- Prove2me | Theorems.hex_4f.hex_f7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RadicalPowers_Lifts_of_hyp
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers.Lifts.of_hyp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:06:19.721851+00:00
-- url     : https://prove2.me/theorems/4ff7a937-74b8-53e2-abda-577b1af3c199
-- title:
--   Lifts: of hyp
-- statement:
--   The Lifts construction uses the of hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TopRankPowers.lean#L169-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TopRankPowers.lean#L169-L172

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_5d.hex_2f.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopRankPowers
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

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
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
variable {F : Type} [Field F] [NumberField F] (X : Data F)
variable (E : Type) [Field E] [NumberField E] [Algebra F E]
variable {E}

theorem GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers.Lifts.of_hyp (h : Lifts) (hX : X.Hyp) {s : Fin X.D → Fin X.N → E} (hs : IsChosen X E s) :
    (∀ (τ : E →+* ℂ) (a : ℕ) (ha : a ≤ (X.baseChange E).a₀),
      ExtensionBound τ hs.good (X.T - a) ∧ LiftBound (X := X.baseChange E) τ hs.good X.beta 1 ha) ∧ Ranks X hs.good := by sorry
