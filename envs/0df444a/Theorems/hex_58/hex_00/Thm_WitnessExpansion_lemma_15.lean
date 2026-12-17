-- Prove2me | Theorems.hex_58.hex_00.Thm_WitnessExpansion_lemma_15
-- name    : WitnessExpansion.lemma_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:53.922479+00:00
-- url     : https://prove2.me/theorems/58000a1a-cae3-52e7-80d7-8869c0de92ba
-- title:
--   Lemma 15 — relation between $S_r(\psi)$ and $c_j(\psi)$
-- statement:
--   For $n\ge4$, a fixed-parity pure state $\psi$ and coefficients $c_j$ with $c_0=1$ satisfying (F129) (they are unique), for every $1\le p\le\lfloor n/4\rfloor$: $S_{n-4p}(\psi)=(-1)^p\sum_{j=p}^{\lfloor n/4\rfloor}4^{n-3j}\binom{2j}{j-p}c_j(\psi)$ (F138).
--
--   Differences from the source:
--   - reading: n-qubit fermionic system → n ≥ 4; reason: standing assumption of Section VII B (p. 13): ‘we assume n ≥ 4 in the following text’, used for Sections VII B-C and Appendix F 2-3
--   - encoding: Majorana indices 1, …, 2n; n modes as n qubits → Fin (2n) (0-based) with the published FermiCap.Gaussian.majorana; basis Fin n → Fin 2; reason: index shift and relabelling
--   - encoding: fixed-parity pure state ψ → IsFixedParityPure n ψ: ψ = |ψ⟩⟨ψ| for a unit vector and ψ Z^{⊗n} = Z^{⊗n} ψ; reason: same objects (p. 14, (F104))
--   - encoding: G_ψ(z) = Σ_ℓ B_ℓ(ψ) z^ℓ as a polynomial identity → genB n ψ in ℝ[X]; reason: same identity
--   - encoding: the c_j(ψ) of Lemma 12 → any c : ℕ → ℝ with c 0 = 1 satisfying (F129); reason: the polynomials (1+z)^{n−4j}(z(1−z)²)^j have distinct lowest degrees j, so such c are unique on j ≤ ⌊n/4⌋
-- source:
--   arXiv:2606.27105v1, Lemma 15, p. 70

import Mathlib
import Definitions.hex_1d.hex_33.Def_WitnessExpansion_Fermion

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian


/-- **Lemma 15** (relation between `S_r(ψ)` and `c_j(ψ)`), arXiv:2606.27105v1, p. 70. For `n ≥ 4`,
a fixed-parity pure state `ψ` and coefficients `c_j(ψ)` as in Lemma 12 (`c_0 = 1` and (F129); they
are unique), for every `1 ≤ p ≤ ⌊n/4⌋`,
`S_{n−4p}(ψ) = (−1)^p Σ_{j=p}^{⌊n/4⌋} 4^{n−3j} C(2j, j−p) c_j(ψ)` (F138). -/
theorem lemma_15 (n : ℕ) (hn : 4 ≤ n) (ψ : Op n) (hψ : IsFixedParityPure n ψ) (c : ℕ → ℝ)
    (hc0 : c 0 = 1) (hc : genB n ψ = ∑ j ∈ Finset.range (n / 4 + 1), Polynomial.C (c j) *
        (1 + Polynomial.X) ^ (n - 4 * j) * (Polynomial.X * (1 - Polynomial.X) ^ 2) ^ j) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n / 4) :
    sFun n (n - 4 * p) ψ = (-1 : ℝ) ^ p * ∑ j ∈ Finset.Icc p (n / 4),
      (4 : ℝ) ^ (n - 3 * j) * ((2 * j).choose (j - p) : ℝ) * c j := by sorry

end WitnessExpansion
