-- Prove2me | Theorems.hex_6d.hex_08.Thm_QPSpinProfile_lemma_2_6_v2
-- name    : QPSpinProfile.lemma_2_6_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T10:36:47.623052+00:00
-- url     : https://prove2.me/theorems/6d08c87c-539a-5bef-84a4-25eb2e708ff5
-- title:
--   Lemma 2.6 (corrected) — profile entropy and benchmark comparison
-- statement:
--   There is a universal constant $C>0$ such that the following holds. Let $n\ge p\ge 2$, let $0\le m\le n-p$ and $r>0$, and let $C_n$ and $B_n$ be nonempty classes of $n$-qubit states such that every $\rho\in C_n$ has a set $J$ with at most $m$ qubits outside it and a $\sigma\in\mathrm{conv}(B_n)$ with $\|M_J(f_\rho-f_\sigma)\|_{n,p}\le r$. Then
--
--   1. $$\mathbb E\,\Delta^{\rm ref}\le C\int_0^{2r}\sqrt{\log\big(2|\mathcal J_{n,m}|\,N(\varepsilon,\mathcal F_{n,p}(C_n))\big)}\,d\varepsilon\;+\;C\,3^{p/2}\sqrt{pm};$$
--   2. $\Delta^{\rm ref}$ is integrable, and for every $t>0$, $\mathbb P(\Delta^{\rm ref}\ge\mathbb E\,\Delta^{\rm ref}+t)\le\exp(-t^2/(8\cdot 3^p))$.
--
--   Here $\Delta^{\rm ref}$ is the positive part of the difference between the maximal energies of $C_n$ and of $B_n$, and the integrand is $\infty$ where the covering number $N$ is infinite.
--
--   **Formalization Note** This replaces `QPSpinProfile.lemma_2_6`, which is disproved: there the term $C3^{p/2}\sqrt{pm}$ fell inside the integral over $(0,2r]$ because the integral was not parenthesised. Here the term is added to the integral, as in the paper; nothing else is changed.
-- source:
--   Al-Ghattas, Gamarnik, Kiani, Beyond light cones: State preparation complexity in quantum spin glasses, arXiv:2610.02166 (https://arxiv.org/abs/2610.02166), p. 23, Lemma 2.6.

import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_ae.hex_77.Def_QPSpinProfile_profile
import Definitions.hex_f9.hex_1f.Def_QPSpinProfile_coverNum
import Definitions.hex_f7.hex_73.Def_QPSpinProfile_maxEnergy
import Definitions.hex_9f.hex_3c.Def_QPSpinProfile_Hhit

namespace QPSpinProfile

open MeasureTheory

theorem lemma_2_6_v2 : ∃ C : ℝ, 0 < C ∧
    ∀ (n p m : ℕ) (Cn Bn : Set (Matrix (Qubits n) (Qubits n) ℂ)) (r : ℝ),
      2 ≤ p → p ≤ n → m ≤ n - p → 0 < r →
      Cn.Nonempty → (∀ ρ ∈ Cn, WildeQIT.IsDensityOperator ρ) →
      Bn.Nonempty → (∀ σ ∈ Bn, WildeQIT.IsDensityOperator σ) →
      (∀ ρ ∈ Cn, ∃ J ∈ admissible n m, ∃ σ ∈ convexHull ℝ Bn,
        profileNorm (coordProj J (profile p ρ - profile p σ)) ≤ r) →
      (∫⁻ g, ENNReal.ofReal (deltaRef n p Cn Bn g) ∂(gaussMeasure n p)
          ≤ ENNReal.ofReal C *
              (∫⁻ ε in Set.Ioc 0 (2 * r),
                (if coverNum ε (profileClass n p Cn) = ⊤ then ⊤ else
                  ENNReal.ofReal (Real.sqrt (Real.log
                    (2 * ((admissible n m).card : ℝ) * ((coverNum ε (profileClass n p Cn)).toNat : ℝ))))))
            + ENNReal.ofReal (C * Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * m))) ∧
      Integrable (deltaRef n p Cn Bn) (gaussMeasure n p) ∧
      ∀ t : ℝ, 0 < t →
        gaussMeasure n p
            {g | (∫ g', deltaRef n p Cn Bn g' ∂(gaussMeasure n p)) + t ≤ deltaRef n p Cn Bn g}
          ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (8 * 3 ^ p))) := by sorry

end QPSpinProfile
