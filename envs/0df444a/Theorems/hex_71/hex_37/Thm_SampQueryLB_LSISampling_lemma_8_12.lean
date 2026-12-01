-- Prove2me | Theorems.hex_71.hex_37.Thm_SampQueryLB_LSISampling_lemma_8_12
-- name    : SampQueryLB.LSISampling.lemma_8_12
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:42:04.10235+00:00
-- url     : https://prove2.me/theorems/71376495-25c1-506a-8f8d-bbb7757901f0
-- title:
--   Lemma 8.12 — local LSI: $\pi_u(\cdot\mid B_R)$ satisfies $\mathrm{LSI}\big(\frac c{R_t+R^2/d}\big)$ for the Euclidean gradient on $B_R$
-- statement:
--   **Setting (§8.1).** Fix $\eta=10^{-3}$, a nonnegative even mollifier $\varrho\in C_c^\infty((-1,1))$ with $\int\varrho=1$, and a radial cutoff $\chi\in C_c^\infty(\mathbb R)$ with $0\le\chi\le1$, $\operatorname{supp}\chi\subset(\frac12,\frac65)$ and $\chi=1$ on $[\frac7{10},\frac{19}{20}]$. For $t\ge4$ let $w=\eta/t$, $\varrho_w(v)=\frac1w\varrho(\frac vw)$, and let the **capped hinge** be $h_t=\hat h_t*\varrho_w$, where $\hat h_t(s)=2t\big((|s|-t)_+-(|s|-3t)_+\big)$. Let $B(x)=\frac34\|x\|^2$ and $\gamma_0=N(0,\frac23I_d)$. For a unit vector $u\in S^{d-1}$ the **latitude** is $s_u(x)=\sqrt d\,\frac{u\cdot x}{\|x\|}$ for $x\ne0$, $s_u(0)=0$, and the **hidden-cap potential** is
--   $$V_u(x)=B(x)-\chi\Big(\frac{\|x\|}{\sqrt d}\Big)h_t(s_u(x)),$$
--   with normalizer $Z_u=\int e^{\chi(\|x\|/\sqrt d)\,h_t(s_u(x))}\gamma_0(dx)$ and law $\pi_u(dx)=Z_u^{-1}e^{\chi(\|x\|/\sqrt d)\,h_t(s_u(x))}\gamma_0(dx)$, the target of $V_u$. The tail of the latitude under $\gamma_0$ is $p_d(a)=\gamma_0(|s_u|\ge a)$, and $R_t=\frac1{p_d(t)\,t^2}$. Throughout §8 the source assumes $t\ge4$ and $d\ge Dt^4$ for a sufficiently large universal constant $D$; constants may depend on $\varrho$ and $\chi$, but not on $d$, $t$ or $u$.
--
--   Write $B_R=\{x\in\mathbb R^d:\|x\|<R\}$ and $\pi_u(\cdot\mid B_R)$ for the conditional law of $\pi_u$ on the ball.
--
--   **Lemma 8.12 (Local LSI).** For every $R>0$, the conditional law $\pi_u(\cdot\mid B_R)$ satisfies
--   $$\mathrm{LSI}\Big(\frac c{R_t+R^2/d}\Big)$$
--   for the Euclidean gradient on $B_R$: for every function $f$ smooth up to the boundary of the ball,
--   $$\mathrm{Ent}_{\pi_u(\cdot\mid B_R)}(f^2)\le\frac{2\,(R_t+R^2/d)}{c}\int\|\nabla f\|^2\,d\pi_u(\cdot\mid B_R).$$
--
--   This is the log-Sobolev inequality for $\pi_u$ conditioned on a ball, whose rate deteriorates with the radius; glued to the Gaussian inequality outside the ball and combined with the global Poincaré inequality (Lemma 8.13), it gives Theorem 10.
--
--   **Formalization Note.** The standing assumption is encoded as: there is $D>0$ such that the statement holds for all real $t\ge4$, all natural $d\ge Dt^4$ and all unit vectors $u$; $D$ and every other constant are chosen after $\varrho,\chi$ and before $t,d,u$. $c$ is a universal constant chosen with $D$. Following §2.1, the test functions on a closed ball are the functions smooth up to the boundary, with no boundary condition; they are the restrictions of functions in $C^\infty(\mathbb R^d)$, so the statement quantifies over all $f\in C^\infty(\mathbb R^d)$. The conditional law is Mathlib's `cond`. $p_d(a)$ is written with its direction, $\gamma_0(|s_{u}|\ge a)$; it does not depend on the unit vector (Lemma 8.5).
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 73–74, Lemma 8.12 (PDF p. 76–77); proof §8.3.2

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace

namespace SampQueryLB.LSISampling

theorem lemma_8_12 (ϱ χ : ℝ → ℝ) (hϱ : IsMollifier ϱ) (hχ : IsRadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ u : Point d, ‖u‖ = 1 → ∀ R : ℝ, 0 < R →
        SatisfiesLSISmooth ((capPi ϱ χ d t u)[|Metric.ball (0 : Point d) R])
          (c / (resistance d u t + R ^ 2 / d)) := by sorry

end SampQueryLB.LSISampling
