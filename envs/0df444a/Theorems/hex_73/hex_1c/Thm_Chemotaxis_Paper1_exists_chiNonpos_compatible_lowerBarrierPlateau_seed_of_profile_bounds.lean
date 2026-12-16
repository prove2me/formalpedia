-- Prove2me | Theorems.hex_73.hex_1c.Thm_Chemotaxis_Paper1_exists_chiNonpos_compatible_lowerBarrierPlateau_seed_of_profile_bounds
-- name    : Chemotaxis.Paper1.exists_chiNonpos_compatible_lowerBarrierPlateau_seed_of_profile_bounds
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:22:31.229426+00:00
-- url     : https://prove2.me/theorems/731ce5f9-ae7c-5ca2-ba1c-41f4902d7d9a
-- title:
--   Conditional existence of a lower barrier with a constant left plateau for nonpositive chemotactic sensitivity
-- statement:
--   Let $m,\alpha,\gamma,\chi\in\mathbb R$ be the parameters of the parabolic–elliptic chemotaxis system, with exponents $m,\alpha,\gamma\ge 1$ and chemotactic sensitivity $\chi\le 0$. Assume $\alpha\le m+\gamma-1$. Let $0<\kappa<1$ be the leading decay rate and let $c=\kappa+\kappa^{-1}$ be the wave speed. Let $\kappa_1>\kappa$ be the rate specifying the right tail, let $\eta>\kappa$ be the rate in the comparison estimate, and let $Q\ge 1$ be the constant entering the barrier threshold. Choose a real rate cap $a$ with
--   $$
--   \kappa<a\le \min\bigl\{(1+\alpha)\kappa,\ m\kappa+\tfrac12,\ 1\bigr\}.
--   $$
--   Let $B\colon\mathbb R\to\mathbb R$ be an arbitrary prescribed lower bound on the barrier amplitude as a function of its secondary decay rate. Suppose $w,U\colon\mathbb R\to\mathbb R$, with $w$ continuous and $w(x)>0$ for every $x\in\mathbb R$. Assume that there exist $\delta>0$ and $L\in\mathbb R$ such that $w(x)\ge\delta$ for every $x\le L$. For some real comparison constant $C\ge 0$, assume
--   $$
--   |w(x)-U(x)|\le C e^{-\eta x}\quad\text{for every }x\in\mathbb R,\qquad
--   \lim_{x\to+\infty} e^{(\kappa_1-\kappa)x}\left(\frac{U(x)}{e^{-\kappa x}}-1\right)=0.
--   $$
--   Here $x$ is the real spatial coordinate, and $\kappa=(c-\sqrt{c^2-4})/2$ is the smaller decay root used in the normalized right tail of the reference profile $U$.
--
--   For a secondary rate $\lambda>\kappa$ and an amplitude $D\ge 1$, define the difference of exponentials $F_{\lambda,D}$, the plateau junction $x_*$, and the plateau barrier $P_{\lambda,D}$ by
--   $$
--   F_{\lambda,D}(x)=e^{-\kappa x}-D e^{-\lambda x},\qquad
--   x_*=\frac{\log(\lambda D/\kappa)}{\lambda-\kappa},\qquad
--   P_{\lambda,D}(x)=\begin{cases}
--   F_{\lambda,D}(x_*) & \text{if } x\le x_*\\
--   F_{\lambda,D}(x) & \text{if } x>x_*.
--   \end{cases}
--   $$
--   The constant subsolution threshold $S_{\lambda,D}$ is the smaller of the sensitivity bound and the plateau height, given explicitly by
--   $$
--   S_{\lambda,D}=\min\left\{\frac{1}{1+|\chi|},\ \left(\frac{\kappa}{\lambda D}\right)^{\kappa/(\lambda-\kappa)}\left(1-\frac{\kappa}{\lambda}\right)\right\}.
--   $$
--   The other amplitude threshold is $T_\lambda=(1+|\chi|K_\lambda)/(c\lambda-\lambda^2-1)$, where the coefficient $K_\lambda$ is
--   $$
--   K_\lambda=\bigl(m(\lambda+\kappa)+1\bigr)\begin{cases}
--   Q^\gamma+\tfrac34 & \text{if }\gamma\kappa=1\\
--   \dfrac{1}{1-\gamma^2\kappa^2} & \text{if }\gamma\kappa<1\\
--   \dfrac{Q^\gamma(\kappa^2\gamma^2-1)+\gamma\kappa}{\kappa^2\gamma^2-1} & \text{if }\gamma\kappa>1.
--   \end{cases}
--   $$
--   Conditional on the stated hypotheses, there exist real numbers $\lambda$ and $D$ satisfying all three conclusions simultaneously.
--   $$
--   \begin{aligned}
--   \text{(1)}\quad &\kappa<\lambda<\min\{\kappa_1,\eta,a,2\kappa\},\qquad
--   \lambda\le\min\bigl\{(1+\alpha)\kappa,\ m\kappa+\tfrac12,\ 1\bigr\},\\
--   \text{(2)}\quad &D\ge 1,\qquad T_\lambda<D,\qquad B(\lambda)<D,\\
--   \text{(3)}\quad &P_{\lambda,D}(x)\le S_{\lambda,D}\quad\text{and}\quad P_{\lambda,D}(x)\le w(x)\quad\text{for every }x\in\mathbb R.
--   \end{aligned}
--   $$
--   1. The secondary rate satisfies the nonpositive-sensitivity lower-barrier conditions together with the stated restrictions on $\kappa,Q,c,\chi,\alpha,m,\gamma$.
--   2. The amplitude meets the unit lower bound and strictly exceeds both the explicit threshold and the prescribed bound at the selected rate.
--   3. The same barrier lies below both the constant subsolution threshold and the profile $w$ on the whole real line.
--
--   The result supplies a single choice of decay rate and amplitude that makes a constant-left-plateau lower barrier compatible with both the quantitative lower-barrier conditions and the global ordering beneath $w$.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityChiNegCompatiblePlateauSeedNatural.lean, lines 20-243, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d2.hex_6e.Def_Chemotaxis_Paper1_WaveLemma42Paper
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Set Topology Real
open Chemotaxis

theorem Chemotaxis.Paper1.exists_chiNonpos_compatible_lowerBarrierPlateau_seed_of_profile_bounds
    (p : CMParams) (Bfun : ℝ → ℝ)
    {c Q κ κ₁ eta cap C : ℝ} {w U : ℝ → ℝ}
    (hκ : 0 < κ) (hκ_one : κ < 1)
    (hκ₁ : κ < κ₁) (heta : κ < eta) (hcap : κ < cap)
    (hQ : 1 ≤ Q)
    (hcapRange :
      cap ≤ min ((1 + p.α) * κ) (min (p.m * κ + 1 / 2) 1))
    (hc : c = κ + κ⁻¹) (hχ : p.χ ≤ 0)
    (hα_le : p.α ≤ p.m + p.γ - 1)
    (hwcont : Continuous w) (hwpos : ∀ x, 0 < w x)
    (hwleft : StrictlyPositiveAtLeft w)
    (hC : 0 ≤ C)
    (henv : ∀ x, |w x - U x| ≤ C * Real.exp (-eta * x))
    (htail : HasWaveRightTailAsymptotic c κ₁ U) :
    ∃ kappaTilde D : ℝ,
      κ < kappaTilde ∧
      kappaTilde < κ₁ ∧
      kappaTilde < eta ∧
      kappaTilde < cap ∧
      kappaTilde < 2 * κ ∧
      PaperLemma42ExactConditions p c κ kappaTilde Q ∧
      1 ≤ D ∧
      paperDMin p.χ Q κ kappaTilde p.m p.γ c < D ∧
      Bfun kappaTilde < D ∧
      (∀ x, lowerBarrierPlateau κ kappaTilde D x ≤
        constantSubsolutionThreshold p.χ κ kappaTilde D) ∧
      ∀ x, lowerBarrierPlateau κ kappaTilde D x ≤ w x := by sorry
