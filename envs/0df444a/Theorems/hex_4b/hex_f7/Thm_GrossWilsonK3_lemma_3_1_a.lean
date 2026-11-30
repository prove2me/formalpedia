-- Prove2me | Theorems.hex_4b.hex_f7.Thm_GrossWilsonK3_lemma_3_1_a
-- name    : GrossWilsonK3.lemma_3_1_a
-- status  : Proved
-- author  : @sideart314
-- created : 2026-11-29T05:28:41.490395+00:00
-- url     : https://prove2.me/theorems/4bf78da3-4174-509e-9d99-a463da4ef0b4
-- title:
--   Lemma 3.1(a): the partial sums converge to a harmonic function $V_0$
-- statement:
--   Fix $\epsilon>0$ and let $D\subset\mathbb{C}$ be the open unit disc. The partial sums
--   $$ T_j=\frac{1}{4\pi}\sum_{n=-j}^{j}\left(\frac{1}{\sqrt{(u+n\epsilon)^2+y_1^2+y_2^2}}-a_{|n|}\right),\qquad a_n=\begin{cases}1/(n\epsilon) & n\neq0\\ 2(-\gamma+\log(2\epsilon))/\epsilon & n=0\end{cases} $$
--   converge uniformly on compact subsets of $D\times\mathbb{R}\setminus\{0\}\times\epsilon\mathbb{Z}$ to a harmonic function $V_0$.
--
--   $V_0$ is the periodic harmonic potential at the core of the Ooguri–Vafa metric.
-- source:
--   M. Gross and P.M.H. Wilson, Large complex structure limits of K3 surfaces, J. Differential Geom. 55 (2000), 475-546, arXiv:math/0008018 (v3, April 2001), https://arxiv.org/abs/math/0008018; §3, Lemma 3.1(a) (p. 21)

import Mathlib
import Definitions.hex_01.hex_54.Def_GrossWilsonK3_OoguriVafa

open Filter Real

namespace GrossWilsonK3

theorem lemma_3_1_a (ε : ℝ) (hε : 0 < ε) :
    TendstoLocallyUniformlyOn (fun j : ℕ => ovPartialSum ε j) (ovV0 ε) atTop (ovDomain ε) ∧
      InnerProductSpace.HarmonicOnNhd (ovV0 ε) (ovDomain ε) := by
  sorry

end GrossWilsonK3
