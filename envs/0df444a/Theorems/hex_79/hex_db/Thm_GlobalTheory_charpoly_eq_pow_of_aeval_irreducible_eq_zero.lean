-- Prove2me | Theorems.hex_79.hex_db.Thm_GlobalTheory_charpoly_eq_pow_of_aeval_irreducible_eq_zero
-- name    : GlobalTheory.charpoly_eq_pow_of_aeval_irreducible_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:24:19.7156+00:00
-- url     : https://prove2.me/theorems/79db3c01-d76b-565a-ac7a-d72bfd38684c
-- title:
--   Global Theory: charpoly eq pow of aeval irreducible eq zero
-- statement:
--   The Global Theory construction uses the charpoly eq pow of aeval irreducible eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleDvdOfDvdCharpolyOfAevalMatrix.lean#L34-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleDvdOfDvdCharpolyOfAevalMatrix.lean#L34-L61

import Mathlib
import Definitions.hex_23.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleDvdOfDvdCharpolyOfAevalMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open GlobalTheory

theorem GlobalTheory.charpoly_eq_pow_of_aeval_irreducible_eq_zero :
    ∀ (K : Type) [Field K] (h N : ℕ) (M : Matrix (Fin h) (Fin h) K) (f : K[X]), f.Monic →
      Irreducible f → Polynomial.aeval M f = 0 → h = f.natDegree * N → M.charpoly = f ^ N := by sorry
