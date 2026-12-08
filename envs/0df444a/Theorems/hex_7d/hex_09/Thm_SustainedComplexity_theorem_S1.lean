-- Prove2me | Theorems.hex_7d.hex_09.Thm_SustainedComplexity_theorem_S1
-- name    : SustainedComplexity.theorem_S1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:45.101634+00:00
-- url     : https://prove2.me/theorems/7d0954cf-702d-5e9c-bc5f-b5dfee596ca4
-- title:
--   Theorem S1 — for almost all (P1)-(P3) Hamiltonians and typical ψ ∼ E_{β,δ} (or E_0), Pr_t[C_ε(ψ_A(t)) ≤ e^{γn/8}] ≤ exp(−e^{γn/8}) with probability > 1 − c e^{−γn/2}
-- statement:
--   Let $|\beta|<\beta_c$ and $\gamma=\frac13(1-|\beta|/\beta_c)$. For almost all Hamiltonians $H$ which satisfy (P1)-(P3), with probability larger than $1-c\exp(-\frac\gamma2n)$ over the choice of the initial state $\psi\sim\mathcal E_{\beta,\delta}$ (or $\mathcal E_0$ at infinite temperature), $\Pr_t[C_\varepsilon(\psi_A(t))\le\exp(\frac\gamma8n)]\le\exp(-\exp(\frac\gamma8n))$ (Eq. (128)) for any $n\ge n_*:=\frac{16}\gamma(7+\log\frac2{\gamma(1-\varepsilon)})$ and any subsystem $A$ with $|A|>(1-\gamma/8)n$, where $c=4(4^{\mathcal V+1}e\mathcal V/h_{\min})^{4\mathcal V}$, $0<\varepsilon<1-\frac2\gamma\exp(7-\gamma n/16)$ and $\delta\ge2^{2\mathcal V+1}$. "Almost all" (footnote 1): the coefficient tuples $(c_P)_{P\in\mathcal P_r}$ producing a Hamiltonian that violates the theorem have zero measure in $[-1,1]^{|\mathcal P_r|}$, $\mathcal P_r$ the Pauli strings of support diameter at most $r$.
--
--   Differences from the source:
--   - encoding: D-dimensional hypercubic lattice Λ with n vertices, periodic boundary conditions allowed → vertices Fin D → Fin L (n = L^D), ℓ¹ graph distance, open or periodic (Boolean parameter); reason: the paper's lattice; both boundary conditions are covered
--   - reading: 𝒱 = number of vertices inside a ball of radius r in the lattice Λ → 𝒱 = #{z ∈ ℤ^D : ‖z‖₁ ≤ r} (ballCount D r); reason: the paper uses 𝒱 as a lattice constant with 2Dr + 1 ≤ 𝒱 ≤ (2r + 1)^D; every ball of the finite lattice has at most 𝒱 vertices
--   - reading: almost all H satisfying (P1)-(P3) (footnote 1) → the tuples in [−1, 1]^{𝒫_r} that satisfy (P2) with h_min and violate the conclusion form a Lebesgue-null set; 𝒫_r excludes the identity (c_I = 0), (P1) and (P3) hold on the cube; reason: footnote 1 measures the violating tuples in [−1, 1]^{|𝒫_r|}
--   - generalization: a null set of H for the given β (and δ, ε) → one null set outside which the conclusion holds for every β, δ, ε simultaneously; reason: the proof's exceptional set is the set without spectral ergodicity (Proposition S2), independent of β, δ, ε; specializes to each fixed choice
--   - reading: ψ ∼ E_{β,δ} (Eq. (18): E_0 restricted to the energy window) → the law E_0 conditioned on the window (ProbabilityTheory.cond); probabilities as real numbers; reason: E_{β,δ} is a conditional law; a window of E_0-probability zero would give the zero measure and the stated probability lower bound would then fail unless vacuous
--   - reading: "(or E_0 at infinite temperature)" → a second clause: γ = 1/3 (β = 0) with ψ ∼ E_0 and the same c; reason: β = 0 gives γ = 1/3; the proof uses Proposition S4 for E_0
--   - reading: with probability … over ψ, … for any subsystem A with |A| > (1 − γ/8)n → one event over ψ: every A with |A| > (1 − γ/8)n satisfies the bound; reason: the proof's good event (energy dispersion) does not depend on A
--   - generalization: Pr_t[·] ≤ b, Pr_t the T → ∞ limit of the uniform probability over [0, T] → limsup_{T→∞} of the Lebesgue (outer) measure fraction of [0, T] is ≤ b (TimeFracLimsupLE); reason: the paper asserts the limit exists (quasiperiodicity, Kronecker-Weyl); a bound on the limsup implies the bound on the limit, and needs neither existence nor measurability of the event
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Theorem S1, SM p. 21 (PDF 30)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
import Definitions.hex_b5.hex_04.Def_SustainedComplexity_Circuits
import Definitions.hex_d5.hex_cc.Def_SustainedComplexity_Lattice
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Theorem S1** (exponential late-time complexity). arXiv:2609.26885v2, Theorem S1, SM p. 21
(PDF 30), with footnote 1.

On the `D`-dimensional hypercubic lattice of side `L` (open or periodic boundary conditions,
`n = L^D` qubits), fix the range `r ≥ 1` and `h_min > 0`, and let `𝒫_r` be the non-identity Pauli
strings of support diameter at most `r`. Outside a Lebesgue-null set of coefficient tuples
`(c_P)_{P∈𝒫_r} ∈ [−1, 1]^{|𝒫_r|}`, every `H = ∑ c_P P` satisfying (P1)-(P3) (i.e. (P2) with `h_min`)
has the following properties, with `c = 4 (4^{𝒱+1} e 𝒱/h_min)^{4𝒱}`:
* for every `|β| < β_c`, `γ = (1 − |β|/β_c)/3`, `δ ≥ 2^{2𝒱+1}`,
  `0 < ε < 1 − (2/γ) exp(7 − γn/16)` and `n ≥ n_* = (16/γ)(7 + log(2/(γ(1 − ε))))`: with
  probability larger than `1 − c exp(−γn/2)` over `ψ ∼ E_{β,δ}`, every subsystem `A` with
  `|A| > (1 − γ/8)n` has `Pr_t[C_ε(ψ_A(t)) ≤ exp(γn/8)] ≤ exp(−exp(γn/8))` (Eq. (128));
* the same at infinite temperature, `γ = 1/3`, with `ψ ∼ E_0`.
`Pr_t` is the long-time fraction (its `limsup`). -/
theorem theorem_S1 (D L : ℕ) (periodic : Bool) (r : ℕ) (hr : 1 ≤ r) (hmin : ℝ)
    (hhmin : 0 < hmin) :
    volume {c : pauliRange D L periodic r → ℝ | c ∈ coeffCube (pauliRange D L periodic r) ∧
      Extensive periodic r hmin (extendCoeff (pauliRange D L periodic r) c) ∧
      ¬ ((∀ β : ℝ, |β| < betaC D r hmin → ∀ δ : ℝ, (2 : ℝ) ^ (2 * ballCount D r + 1) ≤ δ →
          ∀ ε : ℝ, 0 < ε →
          ε < 1 - 2 / ((1 - |β| / betaC D r hmin) / 3) *
            Real.exp (7 - (1 - |β| / betaC D r hmin) / 3 * (Fintype.card (Site D L) : ℝ) / 16) →
          16 / ((1 - |β| / betaC D r hmin) / 3) *
              (7 + Real.log (2 / ((1 - |β| / betaC D r hmin) / 3 * (1 - ε)))) ≤
            (Fintype.card (Site D L) : ℝ) →
          1 - dispersionConst D r hmin *
              Real.exp (-((1 - |β| / betaC D r hmin) / 3 / 2) * (Fintype.card (Site D L) : ℝ)) <
            (ensEbd β δ (hamOf (pauliRange D L periodic r) c)
              {w | LateTimeComplexityBound (hamOf (pauliRange D L periodic r) c) (prodVec w) ε
                ((1 - |β| / betaC D r hmin) / 3)}).toReal) ∧
        (∀ ε : ℝ, 0 < ε →
          ε < 1 - 2 / (1 / 3) * Real.exp (7 - 1 / 3 * (Fintype.card (Site D L) : ℝ) / 16) →
          16 / (1 / 3) * (7 + Real.log (2 / (1 / 3 * (1 - ε)))) ≤ (Fintype.card (Site D L) : ℝ) →
          1 - dispersionConst D r hmin * Real.exp (-(1 / 3 / 2) * (Fintype.card (Site D L) : ℝ)) <
            (ensE0 (Site D L)
              {w | LateTimeComplexityBound (hamOf (pauliRange D L periodic r) c) (prodVec w) ε
                (1 / 3)}).toReal))} = 0 := by sorry

end SustainedComplexity
