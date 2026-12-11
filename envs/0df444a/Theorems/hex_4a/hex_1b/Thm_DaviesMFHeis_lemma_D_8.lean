-- Prove2me | Theorems.hex_4a.hex_1b.Thm_DaviesMFHeis_lemma_D_8
-- name    : DaviesMFHeis.lemma_D_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:11.140659+00:00
-- url     : https://prove2.me/theorems/4a1b4e39-035b-5a5d-ab79-bd0c748c9b93
-- title:
--   Lemma D.8 — $d_\beta=\inf_{R_{\rm Right}}f'_\beta>0$
-- statement:
--   **Lemma D.8.** For every $\beta\ge0$,
--
--   $$d_\beta:=\inf_{y\in R_{\rm Right},\ y<1}f'_\beta(y)>0,\qquad R_{\rm Right}=[x^*+c_\beta,1]\cap[0,1],$$
--
--   with $x^*$ the minimizer of $f_\beta$ and $c_\beta$ the constant of (D.29)–(D.31). ($f_\beta$ is not differentiable at $1$, where $f'_\beta\to+\infty$.)
--
--   **Formalization Note** $c_\beta$ is the supremum of the $c\in[0,(1-x^*)/2]$ for which $f''_\beta\ge\frac12f''_\beta(x^*)$ (for $\beta\ne2$; $f^{(4)}_\beta$ for $\beta=2$) on $[x^*-c,x^*+c]\cap[0,1)$, which is $\min\{\tilde c_\beta,(1-x^*)/2\}$ of (D.30)–(D.31) without an infinite intermediate value.
--
--   Differences from the source:
--   - reading: inf over y ∈ R_Right → inf over y ∈ R_Right, y ≠ 1; reason: the proof: 'lim_{y→1} f'_β(y) = ∞ so we only need to prove a uniform lower bound for y ≠ 1'; f_β has no derivative at 1
--   - encoding: c_β = min{c̃_β, (1−x*)/2} with c̃_β a max (Eq. (D.29)–(D.31)) → c_β = sup of the admissible c in [0, (1−x*)/2]; reason: the admissible c form an interval containing 0, so the two agree; for β < 2 the printed c̃_β is +∞
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma D.8, p. 42

import Definitions.hex_ab.hex_8c.Def_DaviesMFHeis_Laplace

open Set

namespace DaviesMFHeis

/-- **Lemma D.8** (p. 42). For all `β ≥ 0`, `d_β := inf_{y ∈ R_Right, y < 1} f'_β(y) > 0`
(`f_β` is not differentiable at `1`, where `f'_β → +∞`). -/
theorem lemma_D_8 (β : ℝ) (hβ : 0 ≤ β) :
    0 < sInf (deriv (fBeta β) '' (RRight β \ {1})) := by sorry

end DaviesMFHeis
