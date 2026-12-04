-- Prove2me | Theorems.hex_ad.hex_bf.Thm_HGASUndecidable_Main_paddingCodeC_spec
-- name    : HGASUndecidable.Main.paddingCodeC_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-04T06:35:46.639715+00:00
-- url     : https://prove2.me/theorems/adbfb96c-5cae-5aec-90dd-bbcee28c71fe
-- title:
--   Lemma 6.1 (correctness on codes) — the canonical padding code decodes to the padded field
-- statement:
--   Fix $m\le n$ and $j\ge0$, and let $(m,3,\text{terms})$ be a valid code of a cubic homogeneous field $H$ on $\mathbb R^m$ with rational coefficients.
--
--   **Statement.** The canonical padding code of `terms` decodes to a valid code of dimension $n$ and declared degree $3+2j$, and the field of that code is the padded field of Lemma 6.1,
--   $$v\mapsto\|v\|^{2j}\,\big(H(v_0,\dots,v_{m-1}),\,-v_m^3,\dots,-v_{n-1}^3\big).$$
--
--   **Formalization Note** This is the statement `HGASUndecidable.Main.paddingCode_spec` (proved) with the canonical serialization `paddingCodeC` in place of `paddingCode`.
--
--   Differences from the source: none.
-- source:
--   Shevchenko, Liu, Liu (2026), arXiv:2610.12434 (SHA-256 72e185f4750fe9bb72a2f146b2802fa13a97dcdd4f66e0e762b703dc7ddd77a8), Lemma 6.1, printed p. 35 (PDF 37), and step (ii) of the proof of Theorem 2.1

import Definitions.hex_c1.hex_5f.Def_HGASUndecidable_Main_CanonicalCodes

open scoped BigOperators
namespace HGASUndecidable.Main

/-- The canonical padding code of a valid cubic code decodes to a valid code of dimension `n` and
degree `3 + 2j` whose field is the padded field of Lemma 6.1. -/
theorem paddingCodeC_spec {m n : ℕ} (h : m ≤ n) (j : ℕ)
    (terms : List (ℕ × List ℕ × ℚ))
    (hv : ValidCode (m, 3, terms)) :
    ∃ outTerms : List (ℕ × List ℕ × ℚ),
      decodeField (paddingCodeC h j terms) = some (n, 3+2*j, outTerms) ∧
      ValidCode (n, 3+2*j, outTerms) ∧
      codeField (n, 3+2*j, outTerms) = padding h j (codeField (m, 3, terms)) := by sorry

end HGASUndecidable.Main
