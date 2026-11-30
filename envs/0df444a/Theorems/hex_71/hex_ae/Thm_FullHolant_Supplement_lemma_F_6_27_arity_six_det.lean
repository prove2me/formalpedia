-- Prove2me | Theorems.hex_71.hex_ae.Thm_FullHolant_Supplement_lemma_F_6_27_arity_six_det
-- name    : FullHolant.Supplement.lemma_F_6_27_arity_six_det
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:39:24.614493+00:00
-- url     : https://prove2.me/theorems/71aef3db-d62a-52ad-a2f3-07c8a0f96107
-- title:
--   Theorem F.6.27, Step 2 ($r=3$) — $\det H_i(s)=\rho_j\rho_k(\kappa-1)(1-\kappa s^2\rho_i^2)$, which forces $\kappa=1$
-- statement:
--   Let $\rho_1,\rho_2,\rho_3,\kappa \in \mathbb C$, and let $h : \{0,1\}^3 \to \mathbb C$ be the logical coefficient tensor of (F.29):
--   $$h(000) = 1, \quad h(e_i) = \rho_i, \quad h(e_i + e_j) = \kappa \rho_i \rho_j, \quad h(111) = \kappa \rho_1\rho_2\rho_3 .$$
--   For $i \in \{1,2,3\}$ and a phase $s$, let $H_i(s)$ be the $2 \times 2$ matrix in the other two bits $(t_j, t_k)$, $j < k$, obtained by closing the $i$-th edge at phase $s$:
--   $$H_i(s)_{t_j t_k} = h|_{t_i = 0}(t_j,t_k) - s\, h|_{t_i = 1}(t_j,t_k).$$
--   Then:
--
--   1. $h$ has the values displayed in (F.29).
--   2. For every $s \in \mathbb C$ and $\{i,j,k\} = \{1,2,3\}$,
--   $$\det H_i(s) = \rho_j \rho_k (\kappa - 1)(1 - \kappa s^2 \rho_i^2).$$
--   3. If $N \ge 3$ is odd, the $\rho_i$ are nonzero, and $\det H_1(s) = 0$ for every $s \in \mu_N$, then $\kappa = 1$.
--
--   In the arity-six case of Theorem F.6.27, every closed contraction is rank one, so its determinant vanishes at every phase. Item 3 then gives $\kappa = 1$, so the arity-six tensor factors, contradicting irreducibility.
--
--   **Formalization Note.** Bits are `Bool`. The tensor $h$ is written as $\rho_1^{t_1}\rho_2^{t_2}\rho_3^{t_3}$ times $\kappa$ when at least two bits are $1$. Phases in $\mu_N$ are the $s$ with $s^N = 1$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.27, Step 2 ('If r = 3, use Equation (F.29). Let H_i(s) be the two-bit logical coefficient matrix obtained by closing E_i at phase s. For {i,j,k} = [3], det H_i(s) = ρ_j ρ_k (κ − 1)(1 − κ s² ρ_i²). If κ ≠ 1, the contraction is nonzero and hence rank one for every phase, whereas s ↦ s² permutes the odd-order group µ_N. The last factor cannot vanish at two phases. Thus κ = 1'), p.F-50 (PDF p.68); Equation (F.29) of Lemma F.6.26, p.F-49.

import Mathlib

namespace FullHolant.Supplement

theorem lemma_F_6_27_arity_six_det (ρ₁ ρ₂ ρ₃ κ : ℂ) :
    let h : Bool → Bool → Bool → ℂ := fun t₁ t₂ t₃ =>
      (if t₁ then ρ₁ else 1) * (if t₂ then ρ₂ else 1) * (if t₃ then ρ₃ else 1) *
        (if 2 ≤ (if t₁ then 1 else 0) + (if t₂ then 1 else 0) + (if t₃ then 1 else 0) then κ else 1)
    let H₁ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
      !![h false false false - s * h true false false, h false false true - s * h true false true;
         h false true false - s * h true true false, h false true true - s * h true true true]
    let H₂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
      !![h false false false - s * h false true false, h false false true - s * h false true true;
         h true false false - s * h true true false, h true false true - s * h true true true]
    let H₃ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
      !![h false false false - s * h false false true, h false true false - s * h false true true;
         h true false false - s * h true false true, h true true false - s * h true true true]
    (h false false false = 1 ∧ h true false false = ρ₁ ∧ h false true false = ρ₂ ∧
      h false false true = ρ₃ ∧ h true true false = κ * ρ₁ * ρ₂ ∧ h true false true = κ * ρ₁ * ρ₃ ∧
      h false true true = κ * ρ₂ * ρ₃ ∧ h true true true = κ * ρ₁ * ρ₂ * ρ₃) ∧
    (∀ s : ℂ, (H₁ s).det = ρ₂ * ρ₃ * (κ - 1) * (1 - κ * s ^ 2 * ρ₁ ^ 2)) ∧
    (∀ s : ℂ, (H₂ s).det = ρ₁ * ρ₃ * (κ - 1) * (1 - κ * s ^ 2 * ρ₂ ^ 2)) ∧
    (∀ s : ℂ, (H₃ s).det = ρ₁ * ρ₂ * (κ - 1) * (1 - κ * s ^ 2 * ρ₃ ^ 2)) ∧
    (∀ N : ℕ, Odd N → 3 ≤ N → ρ₁ ≠ 0 → ρ₂ ≠ 0 → ρ₃ ≠ 0 →
      (∀ s : ℂ, s ^ N = 1 → (H₁ s).det = 0) → κ = 1) := by sorry

end FullHolant.Supplement
