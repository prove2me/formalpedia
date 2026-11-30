-- Prove2me | Theorems.hex_62.hex_14.Thm_SampQueryLB_LSISampling_basic_properties
-- name    : SampQueryLB.LSISampling.basic_properties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:39:08.565169+00:00
-- url     : https://prove2.me/theorems/6214ab21-cbde-5cf3-a89f-a4ca66ecd6f0
-- title:
--   (85) — basic properties of the hidden-cap family: $V_u\in C^\infty$, $1\le Z_u\le e^{4t^2}$, $\pi_u$ is the target of $V_u$, and $(V_u,\nabla V_u)=(B,\nabla B)$ outside the caps
-- statement:
--   **Setting (§8.1).** Fix $\eta=10^{-3}$, a nonnegative even mollifier $\varrho\in C_c^\infty((-1,1))$ with $\int\varrho=1$, and a radial cutoff $\chi\in C_c^\infty(\mathbb R)$ with $0\le\chi\le1$, $\operatorname{supp}\chi\subset(\frac12,\frac65)$ and $\chi=1$ on $[\frac7{10},\frac{19}{20}]$. For $t\ge4$ let $w=\eta/t$, $\varrho_w(v)=\frac1w\varrho(\frac vw)$, and let the **capped hinge** be $h_t=\hat h_t*\varrho_w$, where $\hat h_t(s)=2t\big((|s|-t)_+-(|s|-3t)_+\big)$. Let $B(x)=\frac34\|x\|^2$ and $\gamma_0=N(0,\frac23I_d)$. For a unit vector $u\in S^{d-1}$ the **latitude** is $s_u(x)=\sqrt d\,\frac{u\cdot x}{\|x\|}$ for $x\ne0$, $s_u(0)=0$, and the **hidden-cap potential** is
--   $$V_u(x)=B(x)-\chi\Big(\frac{\|x\|}{\sqrt d}\Big)h_t(s_u(x)),$$
--   with normalizer $Z_u=\int e^{\chi(\|x\|/\sqrt d)\,h_t(s_u(x))}\gamma_0(dx)$ and law $\pi_u(dx)=Z_u^{-1}e^{\chi(\|x\|/\sqrt d)\,h_t(s_u(x))}\gamma_0(dx)$, the target of $V_u$. The tail of the latitude under $\gamma_0$ is $p_d(a)=\gamma_0(|s_u|\ge a)$, and $R_t=\frac1{p_d(t)\,t^2}$. Throughout §8 the source assumes $t\ge4$ and $d\ge Dt^4$ for a sufficiently large universal constant $D$; constants may depend on $\varrho$ and $\chi$, but not on $d$, $t$ or $u$.
--
--   **Basic properties (§8.1, display (85)).** For every $u\in S^{d-1}$:
--
--   1. $V_u\in C^\infty(\mathbb R^d)$.
--   2. $1\le Z_u\le e^{4t^2}$, and $\pi_u$ is the target distribution of $V_u$, that is $\pi_u(dx)\propto e^{-V_u(x)}dx$.
--   3. The perturbation vanishes, together with its gradient, outside the shell $\{\sqrt d/2<\|x\|<6\sqrt d/5\}$ and on the set $\{|s_u|\le t-w\}$:
--   $$\big(V_u(x),\nabla V_u(x)\big)=\big(B(x),\nabla B(x)\big)\qquad\text{whenever }\|x\|\notin\Big(\frac{\sqrt d}2,\frac{6\sqrt d}5\Big)\ \text{or}\ |s_u(x)|\le t-w.\tag{85}$$
--
--   By (85) the oracle of $V_u$ returns the same replies as the oracle of the known quadratic $B$ unless the query lies in the shell and in a cap; this is what the query lower bound (Proposition 8.8) uses.
--
--   **Formalization Note.** The standing assumption is encoded as: there is $D>0$ such that the statement holds for all real $t\ge4$, all natural $d\ge Dt^4$ and all unit vectors $u$; $D$ and every other constant are chosen after $\varrho,\chi$ and before $t,d,u$. The source calls these three facts immediate and does not number them; they are stated here because Lemma 8.4, Proposition 8.8 and Theorem 10 use them. Item 2 is the equality of measures `capPi = gibbs (capV)`.
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 68, paragraph "Basic properties" and display (85) (PDF p. 71); Definition 8.3, (83)–(84)

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace

namespace SampQueryLB.LSISampling

theorem basic_properties (ϱ χ : ℝ → ℝ) (hϱ : IsMollifier ϱ) (hχ : IsRadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ u : Point d, ‖u‖ = 1 →
        ContDiff ℝ ∞ (capV ϱ χ d t u) ∧
        (1 ≤ capZ ϱ χ d t u ∧ capZ ϱ χ d t u ≤ Real.exp (4 * t ^ 2)) ∧
        capPi ϱ χ d t u = gibbs (capV ϱ χ d t u) ∧
        ∀ x : Point d,
          (‖x‖ ∉ Set.Ioo (Real.sqrt d / 2) (6 * Real.sqrt d / 5) ∨ |lat d u x| ≤ t - capWidth t) →
          capV ϱ χ d t u x = baseB d x ∧ gradient (capV ϱ χ d t u) x = gradient (baseB d) x := by sorry

end SampQueryLB.LSISampling
