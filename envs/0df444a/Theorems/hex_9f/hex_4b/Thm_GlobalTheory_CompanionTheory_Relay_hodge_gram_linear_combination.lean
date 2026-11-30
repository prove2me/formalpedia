-- Prove2me | Theorems.hex_9f.hex_4b.Thm_GlobalTheory_CompanionTheory_Relay_hodge_gram_linear_combination
-- name    : GlobalTheory.CompanionTheory.Relay.hodge_gram_linear_combination
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:55:18.509052+00:00
-- url     : https://prove2.me/theorems/9f4b4328-63ee-5bbc-aa2c-a27fd408432c
-- title:
--   Relay: hodge gram linear combination
-- statement:
--   The Relay construction uses the hodge gram linear combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeGramLinearCombination.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeGramLinearCombination.lean#L9-L10

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_a7.hex_ea.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GGramComb
import Definitions.hex_64.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramLinearCombination
import Theorems.hex_44.hex_51.Thm_PositivityTheory_Xgf_hodge_gram_linear_combination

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

theorem GlobalTheory.CompanionTheory.Relay.hodge_gram_linear_combination : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] (L : LB G.left) (x : Sp ℂ ⟶ S) (n n' : ℕ) (v : Fin n → (epsAt x ⟶ G)) (v' : Fin n' → (epsAt x ⟶ G)) (Γ : Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n') (Fin n) ℂ), (∀ k, IsTanAt G x (v k)) → IsHodgeGram G L x v Γ → (∀ k, IsComb (A k) v (v' k)) → IsHodgeGram G L x v' (A * Γ * Aᴴ) := by sorry
