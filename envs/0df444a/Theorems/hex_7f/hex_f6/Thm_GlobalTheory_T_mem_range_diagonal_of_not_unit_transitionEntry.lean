-- Prove2me | Theorems.hex_7f.hex_f6.Thm_GlobalTheory_T_mem_range_diagonal_of_not_unit_transitionEntry
-- name    : GlobalTheory.T.mem_range_diagonal_of_not_unit_transitionEntry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:28:27.066036+00:00
-- url     : https://prove2.me/theorems/7ff6b3c5-a0ae-5e81-b858-7467be2e47d4
-- title:
--   T: mem range diagonal of not unit transition Entry
-- statement:
--   The T construction uses the mem range diagonal of not unit transition Entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemRangeDiagonalOfNotUnitTransitionEntryStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemRangeDiagonalOfNotUnitTransitionEntryStatement.lean#L9-L10

import Mathlib
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRangeDiagonalOfNotUnitTransitionEntry
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRangeDiagonalOfNotUnitTransitionEntryStatement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_range_diagonal_of_not_unit_transitionEntry : ∀ (F : Type) [Field F] (X Y : Var F) (ι : Type) [Fintype ι] (m : ι → ℕ) (E : Fr (ratOf X) m 0) (E' : Fr (ratOf Y) m m) (φ : X.Fn →ₐ[F] Y.Fn) (f : Y.X ⟶ X.X), Refines E E' φ f → ∀ W : Dbl Y, (∀ u : X.Fn, W.α₁ (φ u) = W.α₂ (φ u)) → ∀ (τ : ι) (a b : Fin (m τ)) (z : W.Z), ∀ A₁ ∈ E'.S (W.p₁ z), ∀ A₂ ∈ E'.S (W.p₂ z), AlmostLow τ a b (A₁.map W.α₁ * (A₂.map W.α₂)⁻¹) → ¬ UnitAt z ((A₁.map W.α₁ * (A₂.map W.α₂)⁻¹) τ a b) → z ∈ Set.range W.δ := by sorry
