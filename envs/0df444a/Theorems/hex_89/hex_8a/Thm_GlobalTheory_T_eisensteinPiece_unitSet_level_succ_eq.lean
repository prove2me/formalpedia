-- Prove2me | Theorems.hex_89.hex_8a.Thm_GlobalTheory_T_eisensteinPiece_unitSet_level_succ_eq
-- name    : GlobalTheory.T.eisensteinPiece_unitSet_level_succ_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:18:24.657869+00:00
-- url     : https://prove2.me/theorems/898a31f2-c2d7-4f64-84ae-caa1ca10fd92
-- title:
--   T: eisenstein Piece unit Set level succ eq
-- statement:
--   The T construction uses the eisenstein Piece unit Set level succ eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisensteinPieceUnitSetLevelSuccEqStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisensteinPieceUnitSetLevelSuccEqStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinPieceUnitSetLevelSuccEq
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_b2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinPieceUnitSetLevelSuccEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eisensteinPiece_unitSet_level_succ_eq : ∀ (p : ℕ) [Fact p.Prime] (N n m k : ℕ) (K : Type) [Field K] [CharZero K] (ψ : DirichletCharacter K (p ^ m)) (c d : ℤ) (w w' v v' : ℤ × ℤ) (ζ : K) (X : Finset (GL (Fin 2) (ZMod (p ^ n)))), IsPrimitiveRoot ζ (N * p ^ (n + 1)) → 0 < N → ¬ p ∣ N → 1 ≤ m → m ≤ n → 3 ≤ k → ¬ (p : ℤ) ∣ c → ¬ (p : ℤ) ∣ d → (p : ℤ) * v.1 ≡ w.1 [ZMOD N] → (p : ℤ) * v.2 ≡ w.2 [ZMOD N] → (p : ℤ) * v'.1 ≡ w'.1 [ZMOD N] → (p : ℤ) * v'.2 ≡ w'.2 [ZMOD N] → (∀ γ ∈ X, ¬ p ∣ ((γ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) 0 0).val ∧ ¬ p ∣ ((γ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) 1 0).val) → ∀ r : ℕ, pieceT N p (n + 1) m k ψ c d v v' ζ (Finset.univ.filter fun γ => Matrix.GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))) γ ∈ X) r = vp p (pieceT N p n m k ψ c d w w' (ζ ^ p) X) r := by sorry
