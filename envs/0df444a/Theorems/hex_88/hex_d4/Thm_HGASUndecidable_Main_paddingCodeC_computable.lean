-- Prove2me | Theorems.hex_88.hex_d4.Thm_HGASUndecidable_Main_paddingCodeC_computable
-- name    : HGASUndecidable.Main.paddingCodeC_computable
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-04T06:26:12.952734+00:00
-- url     : https://prove2.me/theorems/88d420c6-035b-52e8-bc74-4b74290d4ead
-- title:
--   Lemma 6.1 (effectivity) — the canonical padding code is computable
-- statement:
--   Fix $m\le n$ and $j\ge0$. Lemma 6.1 sends a cubic field $H$ on $\mathbb R^m$ to the field $\|v\|^{2j}\,(H(v_0,\dots,v_{m-1}),-v_m^3,\dots,-v_{n-1}^3)$ on $\mathbb R^n$, homogeneous of degree $3+2j$. On codes, this is a substitution and a multiplication of rational polynomials.
--
--   **Statement.** The map that sends a term list `terms` of a code $(m,3,\text{terms})$ to the canonical code of the padded field is computable. The canonical code lists the terms of each coordinate in increasing lexicographic order of their exponent lists.
--
--   **Formalization Note** The earlier statement `HGASUndecidable.Main.paddingCode_computable` used a serialization whose order of terms depends on a choice function, so the map was not determined and the statement could not be proved or refuted (observation of CGTMoyano). This statement uses the canonical serialization `paddingCodeC`. Computability is Mathlib's `Computable` for a map from term lists to natural numbers, with the standard encoding of lists, pairs and rationals.
--
--   Differences from the source:
--   - encoding: "padding is an effective substitution and multiplication of rational polynomials" → computability of one explicit code map with a canonical order of terms; reason: the source fixes no serialization; any fixed explicit one gives an equivalent statement
-- source:
--   Shevchenko, Liu, Liu (2026), arXiv:2610.12434 (SHA-256 72e185f4750fe9bb72a2f146b2802fa13a97dcdd4f66e0e762b703dc7ddd77a8), Lemma 6.1, printed p. 35 (PDF 37), and step (ii) of the proof of Theorem 2.1

import Definitions.hex_c1.hex_5f.Def_HGASUndecidable_Main_CanonicalCodes

namespace HGASUndecidable.Main

/-- Lemma 6.1 / step (ii) of the proof of Theorem 2.1: degree raising and dimension padding is an
effective operation on codes. Stated for the canonical serialization `paddingCodeC`, in which the
terms of each coordinate are listed in increasing lexicographic order of their exponent lists. -/
theorem paddingCodeC_computable {m n : ℕ} (h : m ≤ n) (j : ℕ) :
    Computable (paddingCodeC h j) := by sorry

end HGASUndecidable.Main
