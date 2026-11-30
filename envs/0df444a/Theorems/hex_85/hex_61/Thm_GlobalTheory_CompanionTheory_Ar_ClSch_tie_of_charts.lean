-- Prove2me | Theorems.hex_85.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_tie_of_charts
-- name    : GlobalTheory.CompanionTheory.Ar.ClSch.tie_of_charts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:31:36.151842+00:00
-- url     : https://prove2.me/theorems/8561bc80-39f1-41aa-8362-86417168b950
-- title:
--   Cl Sch: tie of charts
-- statement:
--   The Cl Sch construction uses the tie of charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L480-L639
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L480-L639

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory
variable {Ω : Type} [Field Ω] {X : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.Ar.ClSch.tie_of_charts (o : Type) [CommRing o] [Algebra o Ω] {κ : Type} (x : κ → Ω)
    (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    (B : {c // x c ≠ 0} → Type) [∀ c, CommRing (B c)] (θ : ∀ c, B c →+* Ω)
    (j : ∀ c, Spec (.of (B c)) ⟶ X) [∀ c, IsOpenImmersion (j c)]
    (hinj : ∀ c, Function.Injective (θ c))
    (hrange : ∀ (c : {c // x c ≠ 0}) (a : Ω),
      a ∈ Algebra.adjoin o (Set.range fun i => x i / x c) ↔ a ∈ (θ c).range)
    (hξ : ∀ c, ξ = Spec.map (CommRingCat.ofHom (θ c)) ≫ j c)
    (hcover : ∀ q : X, ∃ c p, j c p = q)
    (hover : ∀ (c d : {c // x c ≠ 0}) (p : Spec (.of (B d))) (s : B d),
      θ d s = x c / x d → s ∉ p.asIdeal → ∃ p', j c p' = j d p)
    (c₀ : {c // x c ≠ 0})
    (hfrac : ∀ a : Ω, ∃ g ∈ Algebra.adjoin o (Set.range fun i => x i / x c₀),
      ∃ h ∈ Algebra.adjoin o (Set.range fun i => x i / x c₀), h ≠ 0 ∧ a = g / h) :
    CoordTie o ξ x ∧ (∀ q : X, genPt ξ ⤳ q) ∧ IsIntegral X := by sorry
