-- Prove2me | Theorems.hex_a7.hex_3e.Thm_UpperTheory_Gal_Ord_alg1
-- name    : UpperTheory.Gal.Ord.alg1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:58:21.142533+00:00
-- url     : https://prove2.me/theorems/a73e17d2-f0f3-5661-a463-0c7f643f90a8
-- title:
--   Ord: alg1
-- statement:
--   The Ord construction uses the alg1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RadicalStalks/PowCardChi.lean#L170-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RadicalStalks/PowCardChi.lean#L170-L272

import Definitions.hex_ae.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_IsConst
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_67.hex_63.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_PowCardChi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES UpperTheory.Gal.Ord
open scoped TensorProduct

theorem UpperTheory.Gal.Ord.alg1 :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (C : Type) [CommRing C] (w : Ideal C) (f : ℕ), 0 < f →
      Nat.card (C ⧸ w) = p ^ f → ∀ (π : Par p w f) (χ : C →+* k) (P : Type 1) [AddCommGroup P] [Module k P] (ρ : C → Module.End k P) (F : Submodule k P)
      (Φ : P →+ P), Lin p π χ ρ F Φ →
      ∀ V W : P →+ P, (∀ y, V y = 0 → ∃ z, Φ z = y) → (∀ y, W (Φ^[f - 1] (ρ π.g y)) = V (ρ π.c y)) → (∀ x ∈ F, W (ρ π.ε x) = 0) →
      ∀ x ∈ F, ∃ z, ρ π.ε x = ρ π.g (Φ^[f] z) := by sorry
