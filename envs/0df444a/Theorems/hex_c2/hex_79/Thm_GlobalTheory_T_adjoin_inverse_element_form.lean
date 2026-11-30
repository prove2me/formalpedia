-- Prove2me | Theorems.hex_c2.hex_79.Thm_GlobalTheory_T_adjoin_inverse_element_form
-- name    : GlobalTheory.T.adjoin_inverse_element_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:14:02.715857+00:00
-- url     : https://prove2.me/theorems/c2798665-0746-5a93-9ea9-6080a991cd2d
-- title:
--   T: adjoin inverse element form
-- statement:
--   The T construction uses the adjoin inverse element form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AdjoinInverseElementFormStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AdjoinInverseElementFormStatement.lean#L6-L9

import Mathlib
import Definitions.hex_66.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinInverseElementForm
import Mathlib
import Definitions.hex_6b.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinInverseElementFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adjoin_inverse_element_form : ∀ (T : Type) (Ω : Type) [Field Ω] [CharZero Ω] (u : T → Ω) (f : Ω) (S : Subalgebra ℚ Ω),
    S = Algebra.adjoin ℚ (insert f⁻¹ (Set.range u)) → ∀ F : MvPolynomial T ℚ, aeval u F = f → f ≠ 0 → ∀ s : S,
    ∃ (G : MvPolynomial T ℚ) (k : ℕ), (s : Ω) * f ^ k = aeval u G := by sorry
