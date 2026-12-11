-- Prove2me | Theorems.hex_be.hex_48.Thm_HaoNing2026_const_b
-- name    : HaoNing2026.const_b
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:25:12.901553+00:00
-- url     : https://prove2.me/theorems/be48fb8f-1964-5bc1-a0f3-c63586f08ae1
-- title:
--   All $b_i$ equal
-- statement:
--   If $a_1,\dots,a_k$ are distinct elements of an abelian group and $b_1=\dots=b_k=c$, then the identity permutation gives pairwise distinct sums $a_i+c$.
-- source:
--   Y. Hao and B. Ning, A proof of the Dasgupta-Karolyi-Serra-Szegedy conjecture, arXiv:2612.04436v1 (2026), proof of Claim 3 (the case where all entries of $b$ are equal)

import Definitions.hex_98.hex_42.Def_HaoNing2026_Defs
import Mathlib

namespace HaoNing2026

theorem const_b {Z : Type*} [AddCommGroup Z] {k : ℕ} (a : Fin k → Z)
    (ha : Function.Injective a) (c : Z) : HasDistinctSums a (fun _ => c) := by sorry

end HaoNing2026
