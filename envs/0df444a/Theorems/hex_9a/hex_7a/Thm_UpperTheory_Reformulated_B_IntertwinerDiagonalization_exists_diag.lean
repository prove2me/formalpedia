-- Prove2me | Theorems.hex_9a.hex_7a.Thm_UpperTheory_Reformulated_B_IntertwinerDiagonalization_exists_diag
-- name    : UpperTheory.Reformulated.B.IntertwinerDiagonalization.exists_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:24.731055+00:00
-- url     : https://prove2.me/theorems/9a7a498c-3b64-4e33-8b4e-3ee67d36ac7c
-- title:
--   Intertwiner Diagonalization: exists diag
-- statement:
--   The Intertwiner Diagonalization construction uses the exists diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IntertwinerDiagonalization.lean#L13-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IntertwinerDiagonalization.lean#L13-L73

import Mathlib
import Definitions.hex_07.hex_07.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntertwinerDiagonalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.IntertwinerDiagonalization.exists_diag :
    ∀ {K : Type} [inst : Field K]
    (M : GL (Fin (2 : ℕ)) K) {x : K},
    x ≠ (1 : K) →
      (↑M : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) K).trace = (1 : K) + x →
        (↑M : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) K).det = x →
          ∃ (g : GL (Fin (2 : ℕ)) K),
            (↑(g * M * g⁻¹) : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) K) = Matrix.diagonal ![(1 : K), x] := by sorry
