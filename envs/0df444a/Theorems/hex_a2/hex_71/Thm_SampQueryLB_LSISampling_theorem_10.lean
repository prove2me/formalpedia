-- Prove2me | Theorems.hex_a2.hex_71.Thm_SampQueryLB_LSISampling_theorem_10
-- name    : SampQueryLB.LSISampling.theorem_10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:41:59.890012+00:00
-- url     : https://prove2.me/theorems/a271378d-df4e-52ff-84eb-fefc10fed8f7
-- title:
--   Theorem 10 — every $\pi_u$ of the hidden-cap family satisfies $\mathrm{LSI}(c/R_t)$, $R_t=1/(p_d(t)t^2)$
-- statement:
--   **Setting (§8.1).** Fix $\eta=10^{-3}$, a nonnegative even mollifier $\varrho\in C_c^\infty((-1,1))$ with $\int\varrho=1$, and a radial cutoff $\chi\in C_c^\infty(\mathbb R)$ with $0\le\chi\le1$, $\operatorname{supp}\chi\subset(\frac12,\frac65)$ and $\chi=1$ on $[\frac7{10},\frac{19}{20}]$. For $t\ge4$ let $w=\eta/t$, $\varrho_w(v)=\frac1w\varrho(\frac vw)$, and let the **capped hinge** be $h_t=\hat h_t*\varrho_w$, where $\hat h_t(s)=2t\big((|s|-t)_+-(|s|-3t)_+\big)$. Let $B(x)=\frac34\|x\|^2$ and $\gamma_0=N(0,\frac23I_d)$. For a unit vector $u\in S^{d-1}$ the **latitude** is $s_u(x)=\sqrt d\,\frac{u\cdot x}{\|x\|}$ for $x\ne0$, $s_u(0)=0$, and the **hidden-cap potential** is
--   $$V_u(x)=B(x)-\chi\Big(\frac{\|x\|}{\sqrt d}\Big)h_t(s_u(x)),$$
--   with normalizer $Z_u=\int e^{\chi(\|x\|/\sqrt d)\,h_t(s_u(x))}\gamma_0(dx)$ and law $\pi_u(dx)=Z_u^{-1}e^{\chi(\|x\|/\sqrt d)\,h_t(s_u(x))}\gamma_0(dx)$, the target of $V_u$. The tail of the latitude under $\gamma_0$ is $p_d(a)=\gamma_0(|s_u|\ge a)$, and $R_t=\frac1{p_d(t)\,t^2}$. Throughout §8 the source assumes $t\ge4$ and $d\ge Dt^4$ for a sufficiently large universal constant $D$; constants may depend on $\varrho$ and $\chi$, but not on $d$, $t$ or $u$.
--
--   A probability measure $\mu$ on $\mathbb R^d$ satisfies $\mathrm{LSI}(\alpha)$ if $\mathrm{Ent}_\mu(f^2)\le\frac2\alpha\int\|\nabla f\|^2d\mu$ for every $f\in C_c^\infty(\mathbb R^d)$ (Definition 2.3).
--
--   **Theorem 10 (Log-Sobolev inequality).** There is a universal constant $c>0$ such that every $\pi_u$ satisfies
--   $$\mathrm{LSI}\Big(\frac c{R_t}\Big),\qquad\text{that is}\qquad \mathrm{Ent}_{\pi_u}(f^2)\le\frac{2R_t}{c}\int\|\nabla f\|^2\,d\pi_u\quad\text{for all }f\in C_c^\infty(\mathbb R^d).$$
--
--   The Holley–Stroock perturbation bound gives only the rate $\frac32e^{-4t^2}$; the rate $c/R_t=c\,p_d(t)t^2=\Theta(te^{-t^2/2})$ is what makes the ratio of the smoothness $C_Lt^2$ to the log-Sobolev rate of order $1/p_d(t)$, matching the query lower bound of Corollary 8.11.
--
--   **Formalization Note.** The standing assumption is encoded as: there is $D>0$ such that the statement holds for all real $t\ge4$, all natural $d\ge Dt^4$ and all unit vectors $u$; $D$ and every other constant are chosen after $\varrho,\chi$ and before $t,d,u$. $c$ is chosen with $D$, after $\varrho,\chi$. $p_d(a)$ is written with its direction, $\gamma_0(|s_{u}|\ge a)$; it does not depend on the unit vector (Lemma 8.5).
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 73, Theorem 10 (PDF p. 76); proof p. 74, §8.3.1

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace

namespace SampQueryLB.LSISampling

theorem theorem_10 (ϱ χ : ℝ → ℝ) (hϱ : IsMollifier ϱ) (hχ : IsRadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ u : Point d, ‖u‖ = 1 →
        SatisfiesLSI (capPi ϱ χ d t u) (c / resistance d u t) := by sorry

end SampQueryLB.LSISampling
