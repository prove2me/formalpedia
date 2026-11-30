-- Prove2me | Theorems.hex_d2.hex_30.Thm_GlobalTheory_T_average_invariant_right_translation
-- name    : GlobalTheory.T.average_invariant_right_translation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:04:58.756278+00:00
-- url     : https://prove2.me/theorems/d230ef89-3ece-56e6-b22d-5917785d6795
-- title:
--   T: average invariant right translation
-- statement:
--   The T construction uses the average invariant right translation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AverageInvariantRightTranslationStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AverageInvariantRightTranslationStatement.lean#L7-L10

import Mathlib
import Definitions.hex_96.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageInvariantRightTranslation
import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_6a.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageInvariantRightTranslationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.average_invariant_right_translation : ∀ (O : Type) [CommRing O] [IsLocalRing O] (n : ℕ) (ϖ : O) (φ : GL (Ix n) O → ℂ),
    (∀ κ, ∀ γ ∈ Gam2 (n := n) ϖ, φ (κ * γ) = φ κ) → ∀ j : GL (Ix n) O,
      avgK ϖ (fun κ => φ (κ * j)) = avgK ϖ φ := by sorry
