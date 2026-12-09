-- Prove2me | Theorems.hex_95.hex_4c.Thm_HaoNing2026_meshulam_lemma21
-- name    : HaoNing2026.meshulam_lemma21
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:55:57.28996+00:00
-- url     : https://prove2.me/theorems/954cd056-c86c-5988-bedf-95ea597a954f
-- title:
--   Lemma 2.1 (Meshulam's uncertainty bound)
-- statement:
--   Let $L$ be a nontrivial finite abelian group and $F:\widehat L\to\mathbb C$ nonzero. If $s=|\operatorname{supp}\widehat F|\le p(L)$, where $\widehat F(x)=\sum_\chi F(\chi)\chi(x)$ (same support as the normalised transform), then the proportion of characters $\chi$ with $F(\chi)=0$ is at most $(s-1)/p(L)$.
-- source:
--   Y. Hao and B. Ning, A proof of the Dasgupta-Karolyi-Serra-Szegedy conjecture, arXiv:2612.04436v1 (2026), Lemma 2.1 (Meshulam [6, Theorem 1.2])

import Definitions.hex_98.hex_42.Def_HaoNing2026_Defs
import Mathlib

namespace HaoNing2026

theorem meshulam_lemma21 {L : Type*} [AddCommGroup L] [Fintype L] [Nontrivial L]
    (F : AddChar L ℂ → ℂ) (hF : F ≠ 0)
    (hs : {x : L | ∑ χ : AddChar L ℂ, F χ * χ x ≠ 0}.ncard ≤ leastPrimeDivisor L) :
    ({χ : AddChar L ℂ | F χ = 0}.ncard : ℚ) / Nat.card (AddChar L ℂ) ≤
      (({x : L | ∑ χ : AddChar L ℂ, F χ * χ x ≠ 0}.ncard : ℚ) - 1) / leastPrimeDivisor L := by sorry

end HaoNing2026
