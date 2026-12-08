-- Prove2me | Theorems.hex_8a.hex_51.Thm_TransducerLCU_lemma_A_2
-- name    : TransducerLCU.lemma_A_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:08.504401+00:00
-- url     : https://prove2.me/theorems/8a51e493-4e1c-5e96-8848-9cd203d3e7d3
-- title:
--   Lemma A.2 — odd real polynomial with $|P|\le1/2$ on $[-1,1]$ and $|P(2b/(1+b^2))-b/(16\rho)|\le\delta$ on $[-\rho,\rho]$, $\deg P=O(\rho^{-1}\log(1/\delta))$
-- statement:
--   There is a universal constant $C>0$ such that for every $0<\rho\le1/4$ and $0<\delta<1/2$ there is a real odd polynomial $P$ with
--   $$|P(x)|\le\tfrac12\ \ (x\in[-1,1])\quad(229),\qquad\Big|P\Big(\frac{2b}{1+b^2}\Big)-\frac b{16\rho}\Big|\le\delta\ \ (b\in[-\rho,\rho])\quad(230),$$
--   and $\deg P\le C\rho^{-1}\log(1/\delta)$ (231).
--
--   Differences from the source:
--   - reading: deg(P) = O((1/ρ) log(1/δ)) → natDegree P ≤ C/ρ · log(1/δ) with one universal C > 0 quantified before ρ, δ; reason: standard meaning of O (reading R1); log(1/δ) > log 2 > 0 here, so no ℓ is needed
--   - encoding: P odd → P.comp (−X) = −P; reason: definition of an odd polynomial
-- source:
--   arXiv:2609.40073v1, Lemma A.2, p. 41

import Mathlib

open Polynomial

namespace TransducerLCU

/-- **Lemma A.2** (arXiv:2609.40073v1, p. 41). There is a universal constant `C > 0` such that for
every `0 < ρ ≤ 1/4` and `0 < δ < 1/2` there is a real odd polynomial `P` with
`|P(x)| ≤ 1/2` for all `x ∈ [−1, 1]` (229), `|P(2b/(1 + b²)) − b/(16ρ)| ≤ δ` for all `b ∈ [−ρ, ρ]`
(230), and `deg P ≤ C ρ⁻¹ log(1/δ)` (231). -/
theorem lemma_A_2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ ρ δ : ℝ, 0 < ρ → ρ ≤ 1 / 4 → 0 < δ → δ < 1 / 2 →
        ∃ P : ℝ[X], P.comp (-X) = -P ∧
          (∀ x : ℝ, -1 ≤ x → x ≤ 1 → |P.eval x| ≤ 1 / 2) ∧
          (∀ b : ℝ, -ρ ≤ b → b ≤ ρ → |P.eval (2 * b / (1 + b ^ 2)) - b / (16 * ρ)| ≤ δ) ∧
          (P.natDegree : ℝ) ≤ C / ρ * Real.log (1 / δ) := by sorry

end TransducerLCU
