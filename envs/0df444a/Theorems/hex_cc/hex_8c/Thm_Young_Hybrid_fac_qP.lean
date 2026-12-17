-- Prove2me | Theorems.hex_cc.hex_8c.Thm_Young_Hybrid_fac_qP
-- name    : Young.Hybrid.fac_qP
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:46.127985+00:00
-- url     : https://prove2.me/theorems/cc8c9244-1c23-58bf-9bee-419cbdcd2e66
-- title:
--   Lemma fac_qP (module QSplit)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem fac_qP : (qP q₁ q₂).factorization p =
--       if 0 < q₂.factorization p ∧ q₂.factorization p < q₁.factorization p
--       then q₁.factorization p else 0
--   ```
--
--   It is used in the proofs of `Young.Hybrid.coprime_outer_R`, `Young.Hybrid.coprime_outer_R_prime`, `Young.Hybrid.outer_mul`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `QSplit`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/QSplit.lean#L94-L97

import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

open Finset
open Young
open Young.Hybrid
variable {q₁ q₂ : ℕ} (p : ℕ)

theorem Young.Hybrid.fac_qP : (qP q₁ q₂).factorization p =
    if 0 < q₂.factorization p ∧ q₂.factorization p < q₁.factorization p
    then q₁.factorization p else 0 := by sorry
