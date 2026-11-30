-- Prove2me | Theorems.hex_51.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptInputs_order_unique
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.CptInputs.order_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:02:08.051194+00:00
-- url     : https://prove2.me/theorems/51db0057-deac-4446-a78d-41298f709b81
-- title:
--   Cpt Inputs: order unique
-- statement:
--   The Cpt Inputs construction uses the order unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/DivMemLineLat.lean#L11-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/DivMemLineLat.lean#L11-L37

import Mathlib
import Definitions.hex_9c.hex_3d.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CompactConjugacyDomainLocal
import Definitions.hex_eb.hex_40.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_DivMemLineLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CptInputs

theorem GlobalTheory.CompanionTheory.Ar.Flat.CptInputs.order_unique {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {F' : Type} [Field F']
    [NumberField F'] (ψ : F' →+* Ω) (L : Lat ξ Ω) (s : Ω) (v : HeightOneSpectrum (𝓞 F')) (π : F')
    (hπ : v.valuation F' π = WithZero.exp (-1 : ℤ)) (p : Cpt ξ)
    (hp : ∀ a : F', v.valuation F' a ≤ 1 → ψ a ∈ regAt ξ p) (hf : ¬ unitAt ξ p (ψ π)) {ρ ρ' : ℚ}
    (h : ∃ (m : ℕ) (k : ℤ), 0 < m ∧ (k : ℚ) = m * ρ ∧ ∀ p : Cpt ξ,
      (∀ a : F', v.valuation F' a ≤ 1 → ψ a ∈ regAt ξ p) → OrderAt L s (ψ π) m k p)
    (h' : ∃ (m : ℕ) (k : ℤ), 0 < m ∧ (k : ℚ) = m * ρ' ∧ ∀ p : Cpt ξ,
      (∀ a : F', v.valuation F' a ≤ 1 → ψ a ∈ regAt ξ p) → OrderAt L s (ψ π) m k p) : ρ = ρ' := by sorry
