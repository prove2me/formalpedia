-- Prove2me | Theorems.hex_6f.hex_ea.Thm_UncloneableBit_lemma_11
-- name    : UncloneableBit.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:59:58.092949+00:00
-- url     : https://prove2.me/theorems/6fea9925-1443-5de7-8a09-7929dbc9af5c
-- title:
--   Lemma 11 (corrected: false as printed — no universal $L$ gives an $e^{-\delta m/2}$ polynomial approximation of $\chi_E$; the item states the negation)
-- statement:
--   Printed claim: with $E=\{U\in\mathcal U(d):\|U-I\|_f<\varepsilon\}$, $\delta<\varepsilon$ and $m>1/\delta$, there is $|\psi_E\rangle\in L^2(\mathcal U(d))$ that is a polynomial of degree $\le2m$ in the entries of $U$ and $\overline U$ with $\||\chi_E\rangle-|\psi_E\rangle\|\le Le^{-\delta m/2}$, for a universal constant $L$.
--
--   The item states that this is false: there is **no** real $L$ such that for every $d\ge1$, all $0<\delta<\varepsilon$ and every integer $m>1/\delta$ some polynomial $p$ of total degree $\le2m$ in $U_{ij}$, $\overline{U_{ij}}$ satisfies $\big(\int_{\mathcal U(d)}|\chi_E(U)-p(U)|^2\,dU\big)^{1/2}\le Le^{-\delta m/2}$.
--
--   Counterexample ($d=1$, $\varepsilon=1$, $\delta=1/2$): on $\mathcal U(1)=S^1$ a polynomial of degree $\le2m$ in $u,\bar u$ is a trigonometric polynomial of degree $\le2m$, and $E$ is the arc $|\theta|<\pi/3$. The best $L^2$ error is the Fourier tail $\big(2\sum_{j>2m}(\sin(j\pi/3)/(\pi j))^2\big)^{1/2}\approx0.224\,m^{-1/2}$, which is not $O(e^{-m/4})$.
--
--   Differences from the source:
--   - correction: ∃ universal L, ∀ d, δ < ε, m > 1/δ: ∃ ψ_E polynomial of degree ≤ 2m with ∥χ_E − ψ_E∥ ≤ L e^{−δm/2} → ¬ (the same statement), with 0 < δ < ε; reason: false as printed: at d = 1, ε = 1, δ = 1/2 the L² error of the best degree-2m approximation is ≈ 0.224 m^{−1/2} ≫ L e^{−m/4}; the printed proof drops the d-dependent term 3K d^{11/12} e^{−d²/4}(2δ + (π²/8)√d(ε² + δ²)) as 'negligible' (p. 11). See DISPROOF.md
--   - reading: fix δ < ε and m > 1/δ → 0 < δ < ε, m ∈ ℕ with 1/δ < m; reason: m > 1/δ presupposes δ > 0; restricting the printed claim to δ > 0 makes its negation stronger
--   - encoding: |ψ_E⟩ ∈ L²(U(d)) with ψ_E(U) a polynomial; ∥·∥ the L² norm → a polynomial p in MvPolynomial over the 2d² variables U_ij, conj U_ij, and the norm (∫ |χ_E − p(U)|² dHaar)^{1/2}; reason: an L² class with a polynomial representative is that polynomial; the integrand is bounded and measurable
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Lemma 11, p. 11

import Mathlib
import Definitions.hex_4b.hex_b8.Def_UncloneableBit_UnitaryGeometry

set_option autoImplicit false

open Matrix MeasureTheory QAdvFew.PoQOracle.Supplement

namespace UncloneableBit

/-- Lemma 11 (corrected: false as printed; the item states its negation), arXiv:2603.08916v2,
p. 11. The printed lemma: with `E = {U ∈ U(d) : ‖U − I‖_f < ε}`, `δ < ε` and `m > 1/δ`, there is
`ψ_E ∈ L²(U(d))`, a polynomial of degree `≤ 2m` in the entries of `U` and `Ū`, with
`‖χ_E − ψ_E‖ ≤ L e^{−δm/2}` for a universal constant `L`. This item asserts that no constant `L`
has this property (already for `d = 1`, where the `L²` error of degree-`2m` trigonometric
approximation of an arc's indicator decays only like `m^{−1/2}`). -/
theorem lemma_11 :
    ¬ ∃ L : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε δ : ℝ, 0 < δ → δ < ε → ∀ m : ℕ, 1 / δ < (m : ℝ) →
      ∃ p : MvPolynomial ((Fin d × Fin d) ⊕ (Fin d × Fin d)) ℂ, p.totalDegree ≤ 2 * m ∧
        Real.sqrt (∫ U, ‖Set.indicator
            {U : Matrix.unitaryGroup (Fin d) ℂ | frobN ((U : Matrix (Fin d) (Fin d) ℂ) - 1) < ε}
            (fun _ => (1 : ℂ)) U - evalUUbar p (U : Matrix (Fin d) (Fin d) ℂ)‖ ^ 2
            ∂haarU (Fin d)) ≤ L * Real.exp (-(δ * m / 2)) := by sorry

end UncloneableBit
