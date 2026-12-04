-- Prove2me | Theorems.hex_99.hex_80.Thm_HGASUndecidable_Main_padding_code_map_exists
-- name    : HGASUndecidable.Main.padding_code_map_exists
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-04T06:55:20.896392+00:00
-- url     : https://prove2.me/theorems/9980b71e-fc13-50bb-8fc5-3759d3337d83
-- title:
--   Lemma 6.1 (effectivity, serialization-free) — some computable code map realizes the padding
-- statement:
--   Fix $m\le n$ and $j\ge0$.
--
--   **Statement.** There is a computable map $f$ on term lists such that, for every valid code $(m,3,\text{terms})$ of a cubic homogeneous field $H$ on $\mathbb R^m$, the number $f(\text{terms})$ decodes to a valid code of dimension $n$ and declared degree $3+2j$ whose field is the padded field of Lemma 6.1,
--   $$v\mapsto\|v\|^{2j}\,\big(H(v_0,\dots,v_{m-1}),\,-v_m^3,\dots,-v_{n-1}^3\big).$$
--
--   **Formalization Note** Only the decoded field of the output is prescribed, not the order of its terms. This is the form suggested by CGTMoyano. It follows from computability and correctness of the canonical padding code, and it is what the code reduction of Theorem 2.1 uses.
--
--   Differences from the source:
--   - encoding: "padding is an effective substitution and multiplication of rational polynomials" → existence of a computable code map with the correct decoded field; reason: the source fixes no serialization
-- source:
--   Shevchenko, Liu, Liu (2026), arXiv:2610.12434 (SHA-256 72e185f4750fe9bb72a2f146b2802fa13a97dcdd4f66e0e762b703dc7ddd77a8), Lemma 6.1, printed p. 35 (PDF 37), and step (ii) of the proof of Theorem 2.1

import Definitions.hex_85.hex_ca.Def_HGASUndecidable_Main_Codes

open scoped BigOperators
namespace HGASUndecidable.Main

/-- Lemma 6.1 / step (ii) of the proof of Theorem 2.1, without fixing a serialization: some
computable map on term lists sends every valid cubic code of dimension `m` to a code that decodes
to a valid code of dimension `n` and degree `3 + 2j` whose field is the padded field. Only the
decoded field is prescribed, not the order of the terms of the output code. -/
theorem padding_code_map_exists {m n : ℕ} (h : m ≤ n) (j : ℕ) :
    ∃ f : List (ℕ × List ℕ × ℚ) → ℕ, Computable f ∧
      ∀ terms : List (ℕ × List ℕ × ℚ), ValidCode (m, 3, terms) →
        ∃ outTerms : List (ℕ × List ℕ × ℚ),
          decodeField (f terms) = some (n, 3+2*j, outTerms) ∧
          ValidCode (n, 3+2*j, outTerms) ∧
          codeField (n, 3+2*j, outTerms) = padding h j (codeField (m, 3, terms)) := by sorry

end HGASUndecidable.Main
