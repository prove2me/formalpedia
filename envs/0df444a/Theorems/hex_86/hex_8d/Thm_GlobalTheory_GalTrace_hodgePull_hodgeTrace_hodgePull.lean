-- Prove2me | Theorems.hex_86.hex_8d.Thm_GlobalTheory_GalTrace_hodgePull_hodgeTrace_hodgePull
-- name    : GlobalTheory.GalTrace.hodgePull_hodgeTrace_hodgePull
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:50:44.899006+00:00
-- url     : https://prove2.me/theorems/868d1322-19d1-57cc-b140-7d45108a1ae3
-- title:
--   Gal Trace: hodge Pull hodge Trace hodge Pull
-- statement:
--   The Gal Trace construction uses the hodge Pull hodge Trace hodge Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HodgePullHodgeTraceHodgePull.lean#L271-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HodgePullHodgeTraceHodgePull.lean#L271-L289

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_98.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgeTraceHodgePull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR KaehlerDifferential GlobalTheory.W1
set_option autoImplicit false
open Opposite TensorProduct Limits GlobalTheory.Points
noncomputable section
open GlobalTheory GlobalTheory.GalTrace

theorem GlobalTheory.GalTrace.hodgePull_hodgeTrace_hodgePull : ∀ (Z : Scheme.{0}) (s : Z ⟶ Sp ℂ) (d : ℕ) [SmoothOfRelativeDimension d s], IsProjOver s →
  ∀ (Y : Scheme.{0}) (s' : Y ⟶ Sp ℂ) (c1 c2 : Y ⟶ Z) (h1 : c1 ≫ s = s') (h2 : c2 ≫ s = s') [IsFinite c1] [Etale c1], IsFinite c2 → Etale c2 →
  ∀ (W : Scheme.{0}) (sW : W ⟶ Sp ℂ) (π : W ⟶ Z) (hπ : π ≫ s = sW) (w : W ⟶ Y), w ≫ c1 = π → Surjective w → Surjective π →
  ∀ (G : Type) [Group G] [Fintype G] (act : G → (W ⟶ W)), GlobalTheory.W1.IsGal π hπ G act →
  (∀ a b : CxPts sW (RingHom.id ℂ), a.1 ≫ w = b.1 ≫ w ↔ ∃ g : G, act g ≫ w = w ∧ b.1 = a.1 ≫ act g) →
  ∀ (R : Finset G), (∀ g : G, ∃! r, r ∈ R ∧ act g ≫ w = act r ≫ w) →
  ∀ (hc : ∀ r : G, (act r ≫ w ≫ c2) ≫ s = sW) (a b : ℕ) (x : hodgeH s a b),
  hodgePull hπ a b (hodgeTrace h1 a b (hodgePull h2 a b x)) = ∑ r ∈ R, hodgePull (hc r) a b x := by sorry
