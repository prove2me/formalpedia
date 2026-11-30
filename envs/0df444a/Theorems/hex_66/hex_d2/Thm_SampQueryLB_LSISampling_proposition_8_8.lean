-- Prove2me | Theorems.hex_66.hex_d2.Thm_SampQueryLB_LSISampling_proposition_8_8
-- name    : SampQueryLB.LSISampling.proposition_8_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:41:42.138526+00:00
-- url     : https://prove2.me/theorems/66d206f8-1848-506a-a55b-b3fe6329a4a6
-- title:
--   Proposition 8.8 — the output of a $q$-query algorithm fails the cap test: $\Pr(X_U\in T_U)\le(1.002\,q+1)\,p_d(t)$
-- statement:
--   **Setting (§8.1).** Fix $\eta=10^{-3}$, a nonnegative even mollifier $\varrho\in C_c^\infty((-1,1))$ with $\int\varrho=1$, and a radial cutoff $\chi\in C_c^\infty(\mathbb R)$ with $0\le\chi\le1$, $\operatorname{supp}\chi\subset(\frac12,\frac65)$ and $\chi=1$ on $[\frac7{10},\frac{19}{20}]$. For $t\ge4$ let $w=\eta/t$, $\varrho_w(v)=\frac1w\varrho(\frac vw)$, and let the **capped hinge** be $h_t=\hat h_t*\varrho_w$, where $\hat h_t(s)=2t\big((|s|-t)_+-(|s|-3t)_+\big)$. Let $B(x)=\frac34\|x\|^2$ and $\gamma_0=N(0,\frac23I_d)$. For a unit vector $u\in S^{d-1}$ the **latitude** is $s_u(x)=\sqrt d\,\frac{u\cdot x}{\|x\|}$ for $x\ne0$, $s_u(0)=0$, and the **hidden-cap potential** is
--   $$V_u(x)=B(x)-\chi\Big(\frac{\|x\|}{\sqrt d}\Big)h_t(s_u(x)),$$
--   with normalizer $Z_u=\int e^{\chi(\|x\|/\sqrt d)\,h_t(s_u(x))}\gamma_0(dx)$ and law $\pi_u(dx)=Z_u^{-1}e^{\chi(\|x\|/\sqrt d)\,h_t(s_u(x))}\gamma_0(dx)$, the target of $V_u$. The tail of the latitude under $\gamma_0$ is $p_d(a)=\gamma_0(|s_u|\ge a)$, and $R_t=\frac1{p_d(t)\,t^2}$. Throughout §8 the source assumes $t\ge4$ and $d\ge Dt^4$ for a sufficiently large universal constant $D$; constants may depend on $\varrho$ and $\chi$, but not on $d$, $t$ or $u$.
--
--   For $u\in S^{d-1}$ let $T_u=\{x\in\mathbb R^d:|s_u(x)|\ge t\}$ be the acceptance region of the **cap test** (Definition 8.7), and let $U$ be a uniform random point of $S^{d-1}$, independent of the algorithm's randomness.
--
--   **Proposition 8.8 (The output fails the cap test).** Let $X_u$ be the output on $V_u$ of a randomized algorithm that makes at most $q$ queries. Then
--   $$\Pr(X_U\in T_U)\ \le\ (1.002\,q+1)\,p_d(t).\tag{87}$$
--
--   An algorithm that makes few queries never sees the caps, so its output is no better than a point chosen without knowledge of $u$, which lies in a cap with probability $p_d(t)$.
--
--   **Formalization Note.** The standing assumption is encoded as: there is $D>0$ such that the statement holds for all real $t\ge4$, all natural $d\ge Dt^4$ and all unit vectors $u$; $D$ and every other constant are chosen after $\varrho,\chi$ and before $t,d,u$. The algorithm is a `WarmAlgorithm d` of the published model run with an initial sample $X_{\mathrm{init}}\sim\nu_0$, where $\nu_0$ is an arbitrary probability measure on $\mathbb R^d$, the same for every $u$, independent of the seed $\omega\sim\mathrm{Unif}[0,1]$. The source's randomized (seed-only) algorithm is the case in which the maps ignore $X_{\mathrm{init}}$; the generalization is the form needed for the warm-start reading of Theorem 9, and the source's argument applies unchanged because $X_{\mathrm{init}}$ is independent of the hidden direction. "Makes at most $q$ queries" is $N\le q$ almost surely on every $V_u$ (the source's $q$-query algorithms, §2.2). The left side is $\mathbb E_U\,\rho_U(T_U)=\int\rho_u(T_u)\,\omega_d(du)$, a lower Lebesgue integral over the uniform law $\omega_d$ on the sphere, where $\rho_u$ is the output law on $V_u$. $p_d(a)$ is written with its direction, $\gamma_0(|s_{u}|\ge a)$; it does not depend on the unit vector (Lemma 8.5).
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 71, Proposition 8.8 (PDF p. 74); proof p. 71–72; Definition 8.7

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace

namespace SampQueryLB.LSISampling

theorem proposition_8_8 (ϱ χ : ℝ → ℝ) (hϱ : IsMollifier ϱ) (hχ : IsRadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ (A : WarmAlgorithm d) (ν₀ : Measure (Point d)), IsProbabilityMeasure ν₀ → ∀ q : ℕ,
        (∀ u : Point d, ‖u‖ = 1 →
          ∀ᵐ p ∂(ν₀.prod seedLaw), A.numQueries (capV ϱ χ d t u) p.1 p.2 ≤ (q : ℕ∞)) →
        ∀ u₀ : Point d, ‖u₀‖ = 1 →
          ∫⁻ u, outputLaw A (capV ϱ χ d t (u : Point d)) ν₀ (capSet d t (u : Point d)) ∂sphereUnif d ≤
            ENNReal.ofReal ((1.002 * q + 1) * capTail d u₀ t) := by sorry

end SampQueryLB.LSISampling
