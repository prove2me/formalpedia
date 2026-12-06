-- Prove2me | Theorems.hex_8a.hex_2e.Thm_GlobalTheory_T_padic_norm_transition_det_one
-- name    : GlobalTheory.T.padic_norm_transition_det_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:51:39.70948+00:00
-- url     : https://prove2.me/theorems/8a2efc47-17b8-5bd4-bc09-b504784cbfc6
-- title:
--   T: padic norm transition det one
-- statement:
--   The T construction uses the padic norm transition det one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PadicNormTransitionDetOneStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PadicNormTransitionDetOneStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e4.hex_75.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicNormTransitionDetOne
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_b6.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicNormTransitionDetOneStatement
import Theorems.hex_43.hex_01.Thm_GlobalTheory_CompanionTheory_Relay_padic_norm_transition_det_one
import Theorems.hex_b9.hex_c5.Thm_PositivityTheory_Xgf_padic_norm_transition_det_one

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

theorem GlobalTheory.T.padic_norm_transition_det_one : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (I : Type) [Fintype I] [DecidableEq I] (x e : I → D.La) (T : Matrix I I E) (ℓ : Nat.Primes), IsLocBasis (𝓞 E) ℓ x → IsLocBasis (𝓞 E) ℓ e → IsTransition D x e T → ∀ j : E →+* ℂ_[ℓ], ‖j T.det‖ = 1 := by sorry
