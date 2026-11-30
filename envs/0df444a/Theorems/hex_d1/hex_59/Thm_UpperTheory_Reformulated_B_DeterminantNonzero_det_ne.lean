-- Prove2me | Theorems.hex_d1.hex_59.Thm_UpperTheory_Reformulated_B_DeterminantNonzero_det_ne
-- name    : UpperTheory.Reformulated.B.DeterminantNonzero.det_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:15.893673+00:00
-- url     : https://prove2.me/theorems/d159b666-1444-5c58-a72d-17cc3929b9cb
-- title:
--   Determinant Nonzero: det ne
-- statement:
--   The Determinant Nonzero construction uses the det ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DeterminantNonzero.lean#L3-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DeterminantNonzero.lean#L3-L26

import Mathlib
import Definitions.hex_1e.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DeterminantNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.DeterminantNonzero.det_ne {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (σ : E ≃ₐ[F] E) (hσ : ∀ τ : E ≃ₐ[F] E, τ ∈ Subgroup.zpowers σ) {m : ℕ}
    (hm : Module.finrank F E = m + 1) (b : Module.Basis (Fin (m + 1)) F E) :
    (Matrix.of fun (i j : Fin (m + 1)) => (σ ^ (i : ℕ)) (b j)).det ≠ 0 := by sorry
