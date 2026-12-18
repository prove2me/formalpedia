-- Prove2me | Theorems.hex_b4.hex_2e.Thm_DoubleDiagonal_lemma_9
-- name    : DoubleDiagonal.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:22:38.718702+00:00
-- url     : https://prove2.me/theorems/b42eb3a8-a06f-5dfa-9468-00eb1ae3e092
-- title:
--   Lemma 9 — ε-partials of the steady-state map at ε = 0
-- statement:
--   Under Assumption 2, for every $a>0$, every $\alpha_L$ and every point $(s_C,s_T)$ with $s_C,s_T\ge0$, with $D=a+s_C+s_T$: $\partial F_1/\partial\varepsilon|_{\varepsilon=0}=s_Cs_T/(2D^2)$ and $\partial F_2/\partial\varepsilon|_{\varepsilon=0}=-s_T(a+s_C)/(2D^2)$ (63).
--
--   Differences from the source:
--   - generalization: partials at the ε = 0 experimental steady state (s*_C, s*_T), α_L ∈ (0, 1) → at every (s_C, s_T) with s_C, s_T ≥ 0, for every real α_L; reason: the computation uses only D > 0; the steady state of Lemma 7 is such a point
--   - generalization: partial derivative in ε ≥ 0 at ε = 0 → two-sided derivative (HasDerivAt) of the formulas (31)-(32) at ε = 0; reason: F₁, F₂ are rational in ε with positive denominators near 0; the two-sided derivative implies the one-sided one
-- source:
--   arXiv:2610.41294v1, Lemma 9, p. 23 (PDF 23)

import Mathlib
import Definitions.hex_f8.hex_aa.Def_DoubleDiagonal_SingleExperiment

namespace DoubleDiagonal

/-- Lemma 9 (arXiv:2610.41294v1, p. 23), stated at every point `(s_C, s_T)` with
`s_C, s_T ≥ 0` (in particular at the experimental steady state of Lemma 7).  The partial
derivatives of `F₁`, `F₂` of (31)–(32) with respect to `ε` at `ε = 0` are
`B₁ = s_C s_T/(2D²)` and `B₂ = −s_T (a + s_C)/(2D²)` with `D = a + s_C + s_T` (63). -/
theorem lemma_9 (a αL sC sT : ℝ) (ha : 0 < a) (hsC : 0 ≤ sC) (hsT : 0 ≤ sT) :
    let D := a + sC + sT
    HasDerivAt (fun ε => F1 a αL ε sC sT) (sC * sT / (2 * D ^ 2)) 0 ∧
    HasDerivAt (fun ε => F2 a αL ε sC sT) (-(sT * (a + sC)) / (2 * D ^ 2)) 0 := by sorry

end DoubleDiagonal
