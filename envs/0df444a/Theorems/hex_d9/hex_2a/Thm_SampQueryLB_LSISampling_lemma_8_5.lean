-- Prove2me | Theorems.hex_d9.hex_2a.Thm_SampQueryLB_LSISampling_lemma_8_5
-- name    : SampQueryLB.LSISampling.lemma_8_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:41:07.143309+00:00
-- url     : https://prove2.me/theorems/d92a940c-5254-5035-b39e-df46ccbaafe3
-- title:
--   Lemma 8.5 — the latitude has density $q_d$ under $\gamma_0$; $q_d\le e^{5/d}\varphi$, $0.99\varphi\le q_d\le1.01\varphi$ on $|s|\le3t$, $p_d(t)=\Theta(e^{-t^2/2}/t)$, $p_d(t-w)\le1.002\,p_d(t)$
-- statement:
--   Let $\gamma_0=N(0,\frac23I_d)$ on $\mathbb R^d$ and, for a unit vector $u\in S^{d-1}$, let $s_u(x)=\sqrt d\,\frac{u\cdot x}{\|x\|}$ ($x\ne0$), $s_u(0)=0$, be the latitude (Definition 8.3). Under $\gamma_0$ the direction $x/\|x\|$ is uniform on the sphere and independent of the radius, so the law of $s_u(x)$ does not depend on $u$. Write $p_d(a)=\gamma_0(|s_u|\ge a)$ for its tail, $\varphi(s)=(2\pi)^{-1/2}e^{-s^2/2}$ for the standard Gaussian density, and $w=\eta/t$ with $\eta=10^{-3}$.
--
--   **Lemma 8.5 (Spherical density and tail comparison).** The latitude $s_u(x)$ has density
--   $$q_d(s)=\frac{\Gamma(d/2)}{\sqrt{\pi d}\,\Gamma((d-1)/2)}\Big(1-\frac{s^2}d\Big)^{(d-3)/2}\qquad(|s|<\sqrt d),$$
--   and $q_d(s)=0$ otherwise. Under the standing assumption $t\ge4$, $d\ge Dt^4$:
--
--   1. $q_d(s)\le e^{5/d}\varphi(s)$ for all $s\in\mathbb R$;
--   2. $0.99\,\varphi(s)\le q_d(s)\le1.01\,\varphi(s)$ for $|s|\le3t$;
--   3. $p_d(t)=\Theta(e^{-t^2/2}/t)$;
--   4. $p_d(t-w)\le1.002\,p_d(t)$.
--
--   The latitude is close to a standard Gaussian on the scale of $t$, and its tail is what makes the caps light: a point chosen without knowledge of $u$ lands in a cap with probability $p_d(t)$.
--
--   **Formalization Note.** The standing assumption is encoded as: there is $D>0$ such that the statement holds for all real $t\ge4$, all natural $d\ge Dt^4$ and all unit vectors $u$; $D$ and every other constant are chosen after $\varrho,\chi$ and before $t,d,u$. The density statement is the equality of measures: the image of $\gamma_0$ under $s_u$ is $q_d(s)\,ds$. Item 3 is $c_-\,e^{-t^2/2}/t\le p_d(t)\le c_+\,e^{-t^2/2}/t$ with universal $c_-,c_+>0$ chosen before $t,d$. No mollifier or cutoff enters this lemma.
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 70, Lemma 8.5 (PDF p. 73); proof in Appendix C.1

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace

namespace SampQueryLB.LSISampling

theorem lemma_8_5 :
    ∃ D : ℝ, 0 < D ∧ ∃ cm : ℝ, 0 < cm ∧ ∃ cp : ℝ, 0 < cp ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ u : Point d, ‖u‖ = 1 →
        (gamma0 d).map (lat d u) = volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)) ∧
        (∀ s, latDensity d s ≤ Real.exp (5 / d) * phi s) ∧
        (∀ s, |s| ≤ 3 * t → 0.99 * phi s ≤ latDensity d s ∧ latDensity d s ≤ 1.01 * phi s) ∧
        (cm * (Real.exp (-t ^ 2 / 2) / t) ≤ capTail d u t ∧
          capTail d u t ≤ cp * (Real.exp (-t ^ 2 / 2) / t)) ∧
        capTail d u (t - capWidth t) ≤ 1.002 * capTail d u t := by sorry

end SampQueryLB.LSISampling
