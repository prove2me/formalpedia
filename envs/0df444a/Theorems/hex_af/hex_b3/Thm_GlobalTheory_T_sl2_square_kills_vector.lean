-- Prove2me | Theorems.hex_af.hex_b3.Thm_GlobalTheory_T_sl2_square_kills_vector
-- name    : GlobalTheory.T.sl2_square_kills_vector
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:16:37.074843+00:00
-- url     : https://prove2.me/theorems/afb3bbf8-31aa-5ec8-8c3b-7649ea6c90ed
-- title:
--   T: sl2 square kills vector
-- statement:
--   The T construction uses the sl2 square kills vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Sl2SquareKillsVectorStatement.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Sl2SquareKillsVectorStatement.lean#L9-L14

import Mathlib
import Definitions.hex_7a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sl2SquareKillsVector
import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_e8.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sl2SquareKillsVectorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sl2_square_kills_vector : ∀ {n : ℕ} {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    (E : Fin n → Fin n → Module.End ℂ Z), Formalism.REAL.GlRel E →
    (∀ x y (f g : Z), ⟪E x y f, g⟫_ℂ = ⟪f, E y x g⟫_ℂ) → ∀ {i j : Fin n}, i ≠ j → ∀ {a : Z}, a ≠ 0 →
    ∀ {p r : ℝ}, E i i a = (p : ℂ) • a → E j j a = (r : ℂ) • a → (∃ m : ℤ, p - r = m) → -1 ≤ p - r →
    (E i j a = 0 ∨ E j i a = 0) → ((E i j) ^ 2) a = 0 := by sorry
