-- Prove2me | Theorems.hex_97.hex_8b.Thm_GlobalTheory_CompanionTheory_Relay_exists_local_basis_cm_order
-- name    : GlobalTheory.CompanionTheory.Relay.exists_local_basis_cm_order
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:39:48.51784+00:00
-- url     : https://prove2.me/theorems/978b53b4-b44a-5bbe-9a1d-8db6ac0872a8
-- title:
--   Relay: exists local basis cm order
-- statement:
--   The Relay construction uses the exists local basis cm order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsLocalBasisCmOrder.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsLocalBasisCmOrder.lean#L9-L10

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_1e.hex_ea.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DOkBasis
import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsLocalBasisCmOrder
import Theorems.hex_74.hex_74.Thm_PositivityTheory_Xgf_exists_local_basis_cm_order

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

theorem GlobalTheory.CompanionTheory.Relay.exists_local_basis_cm_order : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (ℓ : ℕ), ℓ.Prime → ∃ (f : ℕ) (b : Fin f → 𝓞 E), 2 * f = Module.finrank ℚ E ∧ IsLocBasis (Algebra.adjoin ℤ {H.w0}) ℓ b := by sorry
