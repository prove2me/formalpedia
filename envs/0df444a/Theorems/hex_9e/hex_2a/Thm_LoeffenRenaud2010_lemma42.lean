-- Prove2me | Theorems.hex_9e.hex_2a.Thm_LoeffenRenaud2010_lemma42
-- name    : LoeffenRenaud2010.lemma42
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:09:41.278831+00:00
-- url     : https://prove2.me/theorems/9e2a51cc-deac-5821-9da2-c6db21eae440
-- title:
--   Lemma 4.2: unimodality of the barrier coefficient
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero, with nonmonotone paths, Gaussian coefficient $\sigma$, signed Lévy measure $\nu$ on $(-\infty,0)$ and Laplace exponent $\psi$. Fix $q>0$ and a $q$-scale function $W=W^{(q)}$. Assume $W\in C^1(0,\infty)$. Suppose $\int_{(-\infty,-1]}(-y)\nu(dy)<\infty$ and put $m=\psi'(0+)=\gamma+\int_{(-\infty,-1]}y\,\nu(dy)$, where $\gamma$ is the drift parameter for the cutoff $|y|<1$. Let $S\in\mathbb R$ and $0<K\le1$. Define $\overline W(x)=\int_0^x W(y)\,dy$, $A(x)=K(1-mW(x)+q\overline W(x))+SqW(x)$, $F(x)=(1-A(x))/d(x)$ with $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Division by $+\infty$ is zero. Let $B=\{b\ge0:F(b)\ge F(x)\text{ for every }x\ge0\}$ and $b^*=\sup B$ in the reals. If $W'$ is log-convex on $(0,\infty)$, then $B$ has greatest element $b^*$. There exists $a\ge0$ such that $F$ is nondecreasing on $(0,a)$ and nonincreasing on $(a,\infty)$. In particular $F$ is nonincreasing on $(b^*,\infty)$.
-- source:
--   Loeffen and Renaud (2010), Insurance: Mathematics and Economics 46(1), 98–108, doi:10.1016/j.insmatheco.2009.09.006; accepted manuscript dated 21 September 2009, https://pure.manchester.ac.uk/ws/portalfiles/portal/24537020/POST-PEER-REVIEW-NON-PUBLISHERS.PDF, manuscript pp. 16–18.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem LoeffenRenaud2010.lemma42
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hlc : LoeffenRenaud2010.LogConvex (deriv W)) :
    IsGreatest (LoeffenRenaud2010.maximisers W q (LoeffenRenaud2010.meanRate X) S K) (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K) ∧
      (∃ a : ℝ, 0 ≤ a ∧ MonotoneOn (LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K) (Ioo 0 a) ∧
        AntitoneOn (LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K) (Ioi a)) ∧
      AntitoneOn (LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K) (Ioi (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K)) := by sorry
