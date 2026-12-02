-- Prove2me | Theorems.hex_d9.hex_a3.Thm_Arxivphysics_0610143_weak_vacuum_flux_balance
-- name    : Arxivphysics_0610143.weak_vacuum_flux_balance
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-01T22:16:59.189602+00:00
-- url     : https://prove2.me/theorems/d9a37136-3026-5071-9f7f-0b8ebc368ffc
-- title:
--   Weak $H^1_{\mathrm{loc}}$ vacuum Wronskian flux balance across a reciprocal periodic slab
-- statement:
--   Let $d > 0$, $k, h, \alpha \in \mathbb{R}$, and let $(\varepsilon, \mu)$ be a linear, local, symmetric ($\varepsilon^\top = \varepsilon$, $\mu^\top = \mu$), $y$-decoupled, $d$-periodic grating medium supported in the slab $|z| \le h$ with vacuum outside ($|z| > h$). Let $u_1, u_2 \in H^1_{\mathrm{loc}}(\mathbb{R}^2)$ with weak gradients $g_1, g_2 \in L^2_{\mathrm{loc}}(\mathbb{R}^2, \mathbb{C}^2)$ be weak solutions of the periodic-grating scalar wave equation
--   $$\nabla \cdot (A \nabla u) + k^2 s u = 0, \qquad A = J^\top \varepsilon_{xz}^{-1} J, \quad s = \mu_{yy},$$
--   such that $u_1$ is $\alpha$-quasi-periodic ($u_1(x+d, z) = e^{i\alpha d} u_1(x, z)$) and $u_2$ is $(-\alpha)$-quasi-periodic ($u_2(x+d, z) = e^{-i\alpha d} u_2(x, z)$). Set $Z = |h| + 2$, let $\chi(x) = \varphi_0(x/d) - \varphi_0((x-d)/d)$ be the smooth $d$-period partition-of-unity cutoff formed from a smooth transition $\varphi_0$, and let $\psi_-(z) = \varphi_0(z + Z + 1)$ and $\psi_+(z) = \varphi_0(z - Z)$ be smooth transitions supported across $[-(Z+1), -Z]$ and $[Z, Z+1]$ strictly inside the lower and upper vacuum regions $|z| > h$. Then the weighted weak vacuum Wronskian fluxes across the lower and upper vacuum strips are equal:
--   $$\int_{\mathbb{R}^2} \bigl(u_1(x, z) \partial_z u_2(x, z) - u_2(x, z) \partial_z u_1(x, z)\bigr) \chi(x) \psi_-'(z) \, dx\, dz = \int_{\mathbb{R}^2} \bigl(u_1(x, z) \partial_z u_2(x, z) - u_2(x, z) \partial_z u_1(x, z)\bigr) \chi(x) \psi_+'(z) \, dx\, dz.$$
--   This identity captures the weak-PDE Lorentz reciprocity cancellation inside an arbitrary discontinuous, absorptive periodic slab and reduces grating reciprocity to evaluating the vacuum Wronskian flux in the Rayleigh half-spaces.
-- source:
--   M. Iwanaga, A. S. Vengurlekar, T. Hatano, T. Ishihara, Reciprocal transmittances and reflectances: An elementary proof, arXiv:physics/0610143v4, Sec. II Eq. (1) and Sec. III, PDF pp. 1-2

import Mathlib
import Definitions.hex_fb.hex_e9.Def_Arxivphysics_0610143_Basic

open MeasureTheory Matrix

namespace Arxivphysics_0610143

theorem weak_vacuum_flux_balance (d k h α : ℝ) (hd : 0 < d)
    (ε μ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℂ) (hm : IsReciprocalGratingMedium d h ε μ)
    (u₁ u₂ : ℝ × ℝ → ℂ) (g₁ g₂ : ℝ × ℝ → Fin 2 → ℂ)
    (hu₁ : ∀ R : ℝ, MemLp u₁ 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hg₁ : ∀ i R, MemLp (fun p => g₁ p i) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hwg₁ : ∀ (i : Fin 2) (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, u₁ p * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) = -∫ p, g₁ p i * ((φ p : ℝ) : ℂ))
    (hpde₁ : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, ((∑ i : Fin 2, ∑ j : Fin 2,
          tmCoeff ε p i j * g₁ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) -
        (k : ℂ) ^ 2 * tmPot μ p * u₁ p * ((φ p : ℝ) : ℂ)) = 0)
    (hq₁ : IsQuasiPeriodic d α u₁)
    (hu₂ : ∀ R : ℝ, MemLp u₂ 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hg₂ : ∀ i R, MemLp (fun p => g₂ p i) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hwg₂ : ∀ (i : Fin 2) (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, u₂ p * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) = -∫ p, g₂ p i * ((φ p : ℝ) : ℂ))
    (hpde₂ : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, ((∑ i : Fin 2, ∑ j : Fin 2,
          tmCoeff ε p i j * g₂ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) -
        (k : ℂ) ^ 2 * tmPot μ p * u₂ p * ((φ p : ℝ) : ℂ)) = 0)
    (hq₂ : IsQuasiPeriodic d (-α) u₂) :
    let Z : ℝ := |h| + 2
    let chi : ℝ → ℝ := fun x => Real.smoothTransition (x / d) - Real.smoothTransition ((x - d) / d)
    let psiMinus : ℝ → ℝ := fun z => Real.smoothTransition (z + (Z + 1))
    let psiPlus : ℝ → ℝ := fun z => Real.smoothTransition (z - Z)
    ∫ p : ℝ × ℝ, (u₁ p * g₂ p 1 - u₂ p * g₁ p 1) * ((chi p.1 * deriv psiMinus p.2 : ℝ) : ℂ) =
    ∫ p : ℝ × ℝ, (u₁ p * g₂ p 1 - u₂ p * g₁ p 1) * ((chi p.1 * deriv psiPlus p.2 : ℝ) : ℂ) := by
  sorry

end Arxivphysics_0610143
