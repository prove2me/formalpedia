-- Prove2me | Theorems.hex_4f.hex_4b.Thm_ContiguousCake597_Approximate_cake_binary_reduces_eol
-- name    : ContiguousCake597.Approximate.cake_binary_reduces_eol
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:25:42.287916+00:00
-- url     : https://prove2.me/theorems/4f4b4424-ab6a-42f4-8553-bd271d97c151
-- title:
--   Binary-precision cake cutting reduces to End-of-Line (membership, Lemma 3)
-- statement:
--   Computing a complete contiguous $\varepsilon$-envy-free allocation for explicit normalized rational piecewise-constant additive valuations, with $\varepsilon=p/q>0$ given in binary, reduces to End-of-Line by a polynomial-time search reduction:
--   $$\mathcal C_{\mathrm{binary},\mathrm{general}}\ \le_p\ \textsc{End-of-Line}.$$
--
--   This is the approximate part of Lemma 3 (cited by the paper from Deng–Qi–Saberi 2012 and Hollender–Rubinstein 2025): every $\varepsilon$-envy-free allocation problem with explicitly given valuations lies in PPAD, even with binary $\varepsilon$.
--
--   **Formalization Note** Answers are rational cut vectors $0=\theta_0\le\dots\le\theta_n=1$ together with an arbitrary assignment permutation; End-of-Line is the public `QuasiStrictNE.EndOfLine`.
-- source:
--   Kawase, Roy, Sanpui, PPAD-Completeness of Contiguous Envy-Free Cake Cutting with Additive Valuations, STOC 2027 submission #597 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/597.pdf, Lemma 3, printed p.4 (citing [DQS12, HR25]): "computing a contiguous ε-envy-free allocation [belongs to PPAD], even when ε is given in binary"

import Definitions.hex_5d.hex_35.Def_ContiguousCake597_Approximate_Search

namespace ContiguousCake597.Approximate

theorem cake_binary_reduces_eol :
    CardinalMatching.SearchReduces (CakeProblem .binary false) QuasiStrictNE.EndOfLine := by sorry

end ContiguousCake597.Approximate
