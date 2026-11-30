-- Prove2me | Theorems.hex_73.hex_37.Thm_GlobalTheory_T_exists_local_basis_cm_order
-- name    : GlobalTheory.T.exists_local_basis_cm_order
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:20:04.150135+00:00
-- url     : https://prove2.me/theorems/7337da8e-518c-586a-a6a7-45eb7422d71a
-- title:
--   T: exists local basis cm order
-- statement:
--   The T construction uses the exists local basis cm order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsLocalBasisCmOrderStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsLocalBasisCmOrderStatement.lean#L9-L10

import Mathlib
import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsLocalBasisCmOrder
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsLocalBasisCmOrderStatement
import Theorems.hex_97.hex_8b.Thm_GlobalTheory_CompanionTheory_Relay_exists_local_basis_cm_order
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

theorem GlobalTheory.T.exists_local_basis_cm_order : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (ℓ : ℕ), ℓ.Prime → ∃ (f : ℕ) (b : Fin f → 𝓞 E), 2 * f = Module.finrank ℚ E ∧ IsLocBasis (Algebra.adjoin ℤ {H.w0}) ℓ b := by sorry
