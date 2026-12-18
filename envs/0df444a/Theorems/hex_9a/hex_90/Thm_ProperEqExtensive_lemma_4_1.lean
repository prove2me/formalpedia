-- Prove2me | Theorems.hex_9a.hex_90.Thm_ProperEqExtensive_lemma_4_1
-- name    : ProperEqExtensive.lemma_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:51.768041+00:00
-- url     : https://prove2.me/theorems/9a9021b4-535b-543e-8926-5c3a691bdf34
-- title:
--   Lemma 4.1 — sequentially proper responses with coordinates ≥ (ε/2)^d exist, and a symbolic one is computable in polynomial time
-- statement:
--   For every tree-form decision problem with $d=|\Sigma|$ sequences, every $u\in\mathbb R^\Sigma$ and every $\varepsilon\in(0,2/3]$, there is an $\varepsilon$-sequentially proper best response $x$ with $x[\sigma]\ge(\varepsilon/2)^d$ for every $\sigma$. Moreover, a polynomial-time algorithm maps (the decision problem, rational $u$) to a vector of polynomials in $\varepsilon$ (rational coefficients, exponents in binary) that is a symbolic $\varepsilon$-sequentially proper best response.
--
--   Differences from the source:
--   - reading: "a pure symbolic ε-proper best response" → a symbolic ε-sequentially proper best response: polynomials in ε whose values are ε-sequentially proper best responses for all sufficiently small ε > 0; reason: the construction in the proof is fully mixed and sequentially proper, and the problem (4) is stated for sequentially proper responses
--   - encoding: an efficient algorithm → a CookPvsNP.PolyTimeComputable map from the code of (decision problem, rational u) to the code of the polynomial vector; reason: explicit machine model; u rational for finite input
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Lemma 4.1, p. 10 (PDF 12)

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive

/-- arXiv:2602.10096v1, Lemma 4.1, p. 10 (PDF 12): for every utility vector `u` and every
`ε ∈ (0, 2/3]` there is an `ε`-sequentially proper best response `x` with `x[σ] ≥ (ε/2)^d` for
every sequence `σ` (`d = |Σ|`). Moreover, a polynomial-time algorithm computes, from the
decision problem and a rational `u`, a symbolic `ε`-sequentially proper best response (a vector of
polynomials in `ε`, exponents in binary). -/
theorem lemma_4_1 :
    (∀ (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ), 0 < ε → ε ≤ 2 / 3 →
      ∃ x, T.IsSeqProperBR u ε x ∧ ∀ σ, (ε / 2) ^ T.m ≤ x σ) ∧
    ∃ A : List Bool → List Bool, CookPvsNP.PolyTimeComputable A ∧
      ∀ (T : TFDP) (u : Fin T.m → ℚ), ∃ P : Fin T.m → List (ℚ × ℕ),
        A (T.enc ++ encRatVec u) = encList encPolyTerms (List.ofFn P) ∧
        T.IsSymbolicSeqProperBR (ratVec u) (fun σ => polyOfTerms (P σ)) := by sorry

end ProperEqExtensive
