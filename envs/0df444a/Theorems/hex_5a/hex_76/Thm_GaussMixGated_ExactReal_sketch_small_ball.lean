-- Prove2me | Theorems.hex_5a.hex_76.Thm_GaussMixGated_ExactReal_sketch_small_ball
-- name    : GaussMixGated.ExactReal.sketch_small_ball
-- status  : Proved
-- author  : @mathandai2026
-- created : 2026-12-11T10:28:14.418189+00:00
-- url     : https://prove2.me/theorems/5a764609-dd96-5ff7-a6db-a75c7fea3618
-- title:
--   Small-ball bound for one jet sketch: $\mathbb P(\|W(x)\|^2\le T)\le 3^q\,(T/J_F(x))^{1/4}$
-- statement:
--   Let $F:\mathbb R^n\to\mathbb R^r$ be a nonzero polynomial map of degree at most $q$, and let $v>0$, $T>0$ and $x\in\mathbb R^n$. Draw independent $g_1,\dots,g_q\sim N(0,I_n)$ and $\gamma_1,\dots,\gamma_q\sim N(0,1)$, and form the sketch (16)
--
--   $$W(x)=\sum_{h=0}^{q}\frac{v^{h/2}}{\sqrt{h!}}\,D^hF(x)[g_1,\dots,g_h]\prod_{\ell=h+1}^{q}\gamma_\ell ,\qquad J_F(x)=\sum_{h=0}^{q}\frac{v^h}{h!}\,\|D^hF(x)\|_F^2 .$$
--
--   Then
--
--   $$\mathbb P\big(\|W(x)\|^2\le T\big)\le 3^q\Big(\frac{T}{J_F(x)}\Big)^{1/4}.$$
--
--   Here $J_F(x)>0$, because a highest nonzero derivative of $F$ is a nonzero constant.
--
--   Proof idea (from the proof of Lemma 3.2): for a nonzero matrix $A$, a standard Gaussian vector $G$ and $0<s<1$, $\mathbb E\,\|AG\|^{-s}\le c_s\|A\|_F^{-s}$ with $c_s=\mathbb E\,|G_1|^{-s}$, by the singular value decomposition and convexity of $t\mapsto t^{-s/2}$. Contract the tensor $T_x$, which has $\|T_x\|_F^2=J_F(x)$, one block $(\gamma_\ell,g_\ell)$ at a time, flattening the partly contracted tensor into a matrix whose columns index the next slot. Iterating gives $\mathbb E\,\|W(x)\|^{-1/2}\le c_{1/2}^{\,q}\,J_F(x)^{-1/4}$. Since $c_{1/2}<3$, Markov's inequality gives the bound.
--
--   **Formalization Note**
--
--   - **Indices.** Lean indexes the blocks from $0$ (`Fin q`): the term of order $h$ uses $g_0,\dots,g_{h-1}$ and $\gamma_h,\dots,\gamma_{q-1}$, and its coefficient is $(\sqrt v)^h/\sqrt{h!}$, which equals $v^{h/2}/\sqrt{h!}$ for $v>0$.
--   - **Noise.** `sketchNoise n q` is the joint law of $(g_\ell)_\ell$ and $(\gamma_\ell)_\ell$, and `jet F q v x` is $J_F(x)$, with $\|D^hF(x)\|_F^2$ = `frobSq F h x`.
--   - **Probability.** It is `(sketchNoise n q).real` of the event, and $(T/J_F(x))^{1/4}$ is `Real.rpow`.
--   - **Hypotheses.** `F ≠ 0` and `F.DegLE q` make $J_F(x)>0$. Without them $J_F(x)$ can vanish while $W(x)=0$, and the bound would fail.
-- source:
--   Zheng, Xie, He, Learning Finite Gaussian Location Mixtures via Gated Moments and Posterior Covers, STOC 2027 submission #36 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/36.pdf, PDF p. 10 (printed p. 8), §3.2, proof of Lemma 3.2: the display P(‖W‖² ≤ T) ≤ 3^q (T/J_F)^{1/4}; sketch (16) on PDF p. 9

import Mathlib
import Definitions.hex_d2.hex_07.Def_GaussMixGated_ExactReal_Jet

open MeasureTheory

namespace GaussMixGated.ExactReal

/-- Small-ball bound for one sketch (16) (Zheng–Xie–He, STOC 2027 #36, PDF p. 10, proof of
Lemma 3.2). For a nonzero polynomial map `F` of degree at most `q`, `v > 0` and `T > 0`, one sketch at
a fixed gate input `x` satisfies `P(‖W(x)‖² ≤ T) ≤ 3^q (T / J_F(x))^{1/4}`. -/
theorem sketch_small_ball {n r : ℕ} (F : PolyMap n r) (q : ℕ) (hF : F.DegLE q) (hF0 : F ≠ 0)
    (v T : ℝ) (hv : 0 < v) (hT : 0 < T) (x : Fin n → ℝ) :
    (sketchNoise n q).real {ρ | sqNorm (sketch F q v ρ.1 ρ.2 x) ≤ T} ≤
      3 ^ q * (T / jet F q v x) ^ (1 / 4 : ℝ) := by sorry

end GaussMixGated.ExactReal
