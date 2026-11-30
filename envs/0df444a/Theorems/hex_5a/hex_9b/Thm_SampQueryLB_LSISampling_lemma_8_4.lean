-- Prove2me | Theorems.hex_5a.hex_9b.Thm_SampQueryLB_LSISampling_lemma_8_4
-- name    : SampQueryLB.LSISampling.lemma_8_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:39:08.995775+00:00
-- url     : https://prove2.me/theorems/5a9b71a9-9f4c-57af-b498-d1955babc480
-- title:
--   Lemma 8.4 — $V_u$ is even, $V_u(0)=0$, $V_u(x)\ge\|x\|^2/2$, the origin is the unique minimizer, $\pi_u$ has mean zero, and $\|\nabla^2V_u\|_{op}\le C_Lt^2$
-- statement:
--   **Setting (§8.1).** Fix $\eta=10^{-3}$, a nonnegative even mollifier $\varrho\in C_c^\infty((-1,1))$ with $\int\varrho=1$, and a radial cutoff $\chi\in C_c^\infty(\mathbb R)$ with $0\le\chi\le1$, $\operatorname{supp}\chi\subset(\frac12,\frac65)$ and $\chi=1$ on $[\frac7{10},\frac{19}{20}]$. For $t\ge4$ let $w=\eta/t$, $\varrho_w(v)=\frac1w\varrho(\frac vw)$, and let the **capped hinge** be $h_t=\hat h_t*\varrho_w$, where $\hat h_t(s)=2t\big((|s|-t)_+-(|s|-3t)_+\big)$. Let $B(x)=\frac34\|x\|^2$ and $\gamma_0=N(0,\frac23I_d)$. For a unit vector $u\in S^{d-1}$ the **latitude** is $s_u(x)=\sqrt d\,\frac{u\cdot x}{\|x\|}$ for $x\ne0$, $s_u(0)=0$, and the **hidden-cap potential** is
--   $$V_u(x)=B(x)-\chi\Big(\frac{\|x\|}{\sqrt d}\Big)h_t(s_u(x)),$$
--   with normalizer $Z_u=\int e^{\chi(\|x\|/\sqrt d)\,h_t(s_u(x))}\gamma_0(dx)$ and law $\pi_u(dx)=Z_u^{-1}e^{\chi(\|x\|/\sqrt d)\,h_t(s_u(x))}\gamma_0(dx)$, the target of $V_u$. The tail of the latitude under $\gamma_0$ is $p_d(a)=\gamma_0(|s_u|\ge a)$, and $R_t=\frac1{p_d(t)\,t^2}$. Throughout §8 the source assumes $t\ge4$ and $d\ge Dt^4$ for a sufficiently large universal constant $D$; constants may depend on $\varrho$ and $\chi$, but not on $d$, $t$ or $u$.
--
--   **Lemma 8.4 (Regularity and the known minimizer).** Each $V_u$ is even, with $V_u(0)=0$ and
--   $$V_u(x)\ \ge\ \frac{\|x\|^2}2\qquad\text{for all }x\in\mathbb R^d.$$
--   In particular, the origin is its unique minimizer and $\pi_u$ has mean zero. Moreover,
--   $$\|\nabla^2V_u\|_{op}\le C_L\,t^2\qquad\text{on }\mathbb R^d$$
--   for a universal constant $C_L$.
--
--   This gives the smoothness scale of the family: after rescaling, the potentials of Theorem 9 are $L$-smooth with a known minimizer, and the ratio of $C_Lt^2$ to the log-Sobolev rate of Theorem 10 is the condition number.
--
--   **Formalization Note.** The standing assumption is encoded as: there is $D>0$ such that the statement holds for all real $t\ge4$, all natural $d\ge Dt^4$ and all unit vectors $u$; $D$ and every other constant are chosen after $\varrho,\chi$ and before $t,d,u$. $\|\nabla^2V_u(x)\|_{op}$ is the operator norm of the derivative of the gradient at $x$. "Unique minimizer" is $V_u(0)<V_u(x)$ for $x\ne0$; "mean zero" means the identity is integrable under $\pi_u$ with integral $0$.
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 69, Lemma 8.4 (PDF p. 72); proof p. 69–70

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace

namespace SampQueryLB.LSISampling

theorem lemma_8_4 (ϱ χ : ℝ → ℝ) (hϱ : IsMollifier ϱ) (hχ : IsRadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∃ CL : ℝ, 0 < CL ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ u : Point d, ‖u‖ = 1 →
        (∀ x, capV ϱ χ d t u (-x) = capV ϱ χ d t u x) ∧
        capV ϱ χ d t u 0 = 0 ∧
        (∀ x, ‖x‖ ^ 2 / 2 ≤ capV ϱ χ d t u x) ∧
        (∀ x, x ≠ 0 → capV ϱ χ d t u 0 < capV ϱ χ d t u x) ∧
        MeanZero (capPi ϱ χ d t u) ∧
        ∀ x, ‖fderiv ℝ (gradient (capV ϱ χ d t u)) x‖ ≤ CL * t ^ 2 := by sorry

end SampQueryLB.LSISampling
