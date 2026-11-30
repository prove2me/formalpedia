-- Prove2me | Theorems.hex_62.hex_95.Thm_UpperTheory_Reformulated_B_DiagonalizeTwoByTwo_diagE
-- name    : UpperTheory.Reformulated.B.DiagonalizeTwoByTwo.diagE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:35.286954+00:00
-- url     : https://prove2.me/theorems/6295cc3e-9913-41ec-bc07-46dde34c958c
-- title:
--   Diagonalize Two By Two: diag E
-- statement:
--   The Diagonalize Two By Two construction uses the diag E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DiagonalEntries.lean#L3-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DiagonalEntries.lean#L3-L35

import Mathlib
import Definitions.hex_23.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DiagonalEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.DiagonalizeTwoByTwo.diagE :
    ∀ {κ : Type} [inst : Field κ]
    (M : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) κ) (α : Fin (2 : ℕ) → κ),
    Function.Injective α →
      M.charpoly = ∏ i : Fin (2 : ℕ), (Polynomial.X - (Polynomial.C : κ → Polynomial κ) (α i)) →
        ∃ (P : GL (Fin (2 : ℕ)) κ),
          M * (↑P : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) κ) =
            (↑P : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) κ) * Matrix.diagonal α := by sorry
