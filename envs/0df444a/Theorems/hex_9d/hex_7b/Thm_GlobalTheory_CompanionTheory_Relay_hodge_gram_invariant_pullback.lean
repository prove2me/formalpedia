-- Prove2me | Theorems.hex_9d.hex_7b.Thm_GlobalTheory_CompanionTheory_Relay_hodge_gram_invariant_pullback
-- name    : GlobalTheory.CompanionTheory.Relay.hodge_gram_invariant_pullback
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:07:33.412108+00:00
-- url     : https://prove2.me/theorems/9d7b6887-86b2-5596-8be7-13cf33275265
-- title:
--   Relay: hodge gram invariant pullback
-- statement:
--   The Relay construction uses the hodge gram invariant pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeGramInvariantPullback.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeGramInvariantPullback.lean#L9-L10

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_c6.hex_ff.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GGramPush
import Definitions.hex_0b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramInvariantPullback
import Theorems.hex_ac.hex_7a.Thm_PositivityTheory_Xgf_hodge_gram_invariant_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.Relay.hodge_gram_invariant_pullback : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S S' : Scheme.{0}) (t : SAB H S) (t' : SAB H S') (f : S' ⟶ S) (m : SABMap t' t f) (x' : Sp ℂ ⟶ S') (x : Sp ℂ ⟶ S) (n : ℕ) (v' : Fin n → (epsAt x' ⟶ t'.G)) (v : Fin n → (epsAt x ⟶ t.G)) (Γ : Matrix (Fin n) (Fin n) ℂ), x = x' ≫ f → (∀ k, (v k).left = (v' k).left ≫ m.φ) → (IsHodgeGram t'.G t'.PP.L x' v' Γ ↔ IsHodgeGram t.G t.PP.L x v Γ) := by sorry
