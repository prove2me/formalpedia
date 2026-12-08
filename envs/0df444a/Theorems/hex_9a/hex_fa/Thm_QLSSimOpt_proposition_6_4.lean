-- Prove2me | Theorems.hex_9a.hex_fa.Thm_QLSSimOpt_proposition_6_4
-- name    : QLSSimOpt.proposition_6_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:22.577667+00:00
-- url     : https://prove2.me/theorems/9afa364b-595a-55b1-9e81-6f865a3cfcf4
-- title:
--   Proposition 6.4 — norm-controlled hard family I_z: real Hermitian A_z, ‖A_z‖ = 1, ‖A_z⁻¹‖ = κ, s_* ∈ [ŝ/2, 3ŝ/2], fixed eigenvector, parity bias ≥ cλ^{2m}
-- statement:
--   There are an absolute constant $c>0$, a number $a_0$ of signal qubits and a number $C_q$ of bit queries such that for every $\kappa\ge4$, $1\le\hat s\le\kappa$ and $m\ge1$, in dimension $d=8\ell+8m+4=4L+4$ ($\ell=\lceil8\kappa\rceil$) there are a unit $b$, its preparation unitary $U_b$, $s_*\in[\hat s/2,3\hat s/2]$, a unit vector $e$ and a Hermitian $M$ with $\|M\|\le1$ (all independent of $z$), $z$-independent circuits over the bit oracle with at most $C_q$ bit queries each, and for every $z\in\{0,1\}^m$ a matrix $A_z$ and a unitary $U_{A,z}$, with:
--   1. $A_z$ real Hermitian and invertible, $\|A_z\|=1$, $\|A_z^{-1}\|=\kappa$, $\|A_z^{-1}b\|=s_*$;
--   2. $U_{A,z}$ an exact $(1,a_0,0)$-block-encoding of $A_z$; the four circuits implement $U_{A,z}$, $U_{A,z}^\dagger$ and their controlled versions (with clean ancillas) with the bit oracle of $z$;
--   3. $e\perp b$, $e\perp A_z^{-1}b$, $A_ze=\kappa^{-1}e$;
--   4. $(-1)^{z_1+\cdots+z_m}\langle x_z|M|x_z\rangle\ge c\lambda^{2m}$ for $x_z=A_z^{-1}b/s_*$ (47).
--
--   Differences from the source:
--   - reading: O(·) / Ω(·) bounds and "absolute constant" → one absolute constant (C > 0, or c > 0 for Ω) chosen before every parameter and before the instance; reason: standard absolute-constant reading of the asymptotic notation (pp. 6-33); never a per-parameter constant
--   - reading: "every matrix query, including an adjoint or controlled query, can be simulated with O(1) queries to the bits of z" → four z-independent oracle circuits over the bit oracle, each with ≤ C_q bit queries, implementing U_{A,z}, U_{A,z}†, controlled U_{A,z}, controlled U_{A,z}† with clean ancillas; reason: "Oracle implementation" (p. 28): the circuits and LCU coefficients are independent of z
--   - reading: "a constant number of signal qubits" → an absolute a₀, with α = 1; reason: Theorem 6.1's class uses exact (1, a, 0)-encodings with a = O(1)
--   - encoding: "real Hermitian" → Hermitian with every entry of imaginary part 0; reason: same
--   - encoding: bit oracle |i⟩|c⟩ ↦ |i⟩|c ⊕ z_i⟩ → ⌈log₂ m⌉ index qubits and one target qubit; identity on index strings i ≥ m; reason: unused index strings need some action; the identity is the standard choice
--   - reading: C^d stored on a ⌈log₂ d⌉-qubit data register with zero amplitudes on unused basis states (§2.1, p. 6); Definition 2.1 for d not a power of two left implicit → `dataEmb d` places index j at the bit string of j; `IsBlockEncOn`: U unitary, α > 0, δ ≥ 0, the signal-zero block maps the embedded C^d and the unused basis states each into itself, and ‖A − α·(block on C^d)‖ ≤ δ; `IsStatePrepOn`: U_b|0ⁿ⟩ = |b⟩ zero-padded; reason: the paper does not say what the block does on padding states; for d = 2ⁿ the invariance clause is empty and this is literally Definition 2.1 and Problem 2.2
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Proposition 6.4, p. 27

import Mathlib
import Definitions.hex_33.hex_15.Def_QLSSimOpt_History
import Definitions.hex_12.hex_f4.Def_QLSSimOpt_Problem

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Proposition 6.4 (norm-controlled history family), arXiv:2609.33686v1, p. 27. There are an
absolute `c > 0`, a number `a₀` of signal qubits and a number `C` of bit queries such that for every
`κ ≥ 4`, `1 ≤ ŝ ≤ κ`, `m ≥ 1`, in dimension `d = 4L + 4 = 8ℓ + 8m + 4` there are a unit `b`, its
preparation unitary `U_b`, `s_* ∈ [ŝ/2, 3ŝ/2]`, a unit vector `e` and a Hermitian `M` with `‖M‖ ≤ 1`
(all independent of `z`), and for each `z ∈ {0,1}^m` a matrix `A_z` and a unitary `U_{A,z}`, with:
1. `A_z` real Hermitian, `‖A_z‖ = 1`, `‖A_z⁻¹‖ = κ`, `‖A_z⁻¹b‖ = s_*`;
2. `U_{A,z}` an exact `(1, a₀, 0)`-block-encoding of `A_z`; `U_{A,z}`, `U_{A,z}†` and their controlled
   versions are implemented (with clean ancillas) by fixed `z`-independent circuits making at most `C`
   queries to the bit oracle of `z`;
3. `e ⊥ b`, `e ⊥ A_z⁻¹b`, `A_z e = κ⁻¹e`;
4. `(−1)^{z₁+⋯+z_m}⟨x_z|M|x_z⟩ ≥ cλ^{2m}` for `x_z = A_z⁻¹b/s_*` (47). -/
theorem proposition_6_4 :
    ∃ (c : ℝ) (a₀ Cq : ℕ), 0 < c ∧
      ∀ (κ ŝ : ℝ) (m : ℕ), 4 ≤ κ → 1 ≤ ŝ → ŝ ≤ κ → 1 ≤ m →
        ∃ d : ℕ, d = 8 * histEll κ + 8 * m + 4 ∧
        ∃ (b : EuclideanSpace ℂ (Fin d)) (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ)
          (sstar : ℝ) (e : EuclideanSpace ℂ (Fin d)) (M : Matrix (Fin d) (Fin d) ℂ)
          (Az : (Fin m → Bool) → Matrix (Fin d) (Fin d) ℂ)
          (UAz : (Fin m → Bool) →
            Matrix (Qubits a₀ × Qubits (Nat.clog 2 d)) (Qubits a₀ × Qubits (Nat.clog 2 d)) ℂ)
          (r : ℕ) (c1 c2 : BitCircuit m ((a₀ + Nat.clog 2 d) + r))
          (c3 c4 : BitCircuit m ((1 + (a₀ + Nat.clog 2 d)) + r)),
          ‖b‖ = 1 ∧ IsStatePrepOn (dataEmb d) Ub b ∧ ŝ / 2 ≤ sstar ∧ sstar ≤ 3 * ŝ / 2 ∧
          ‖e‖ = 1 ∧ M.IsHermitian ∧ specNorm M ≤ 1 ∧
          c1.queries () ≤ Cq ∧ c2.queries () ≤ Cq ∧ c3.queries () ≤ Cq ∧ c4.queries () ≤ Cq ∧
          ∀ z : Fin m → Bool,
            (Az z).IsHermitian ∧ (∀ i j, (Az z i j).im = 0) ∧ IsUnit (Az z) ∧
            specNorm (Az z) = 1 ∧ specNorm (Az z)⁻¹ = κ ∧ ‖act (Az z)⁻¹ b‖ = sstar ∧
            IsBlockEncOn (dataEmb d) 1 0 (UAz z) (Az z) ∧
            ImplementsClean (c1.mat (bitOrc m z)) (toWires (UAz z)) ∧
            ImplementsClean (c2.mat (bitOrc m z)) (toWires (UAz z))ᴴ ∧
            ImplementsClean (c3.mat (bitOrc m z)) (ctrlMat (toWires (UAz z))) ∧
            ImplementsClean (c4.mat (bitOrc m z)) (ctrlMat (toWires (UAz z))ᴴ) ∧
            inner ℂ e b = 0 ∧ inner ℂ e (act (Az z)⁻¹ b) = 0 ∧
            act (Az z) e = ((κ⁻¹ : ℝ) : ℂ) • e ∧
            c * histLambda κ ^ (2 * m) ≤
              (if parity z then -1 else 1) *
                (inner ℂ (((sstar⁻¹ : ℝ) : ℂ) • act (Az z)⁻¹ b)
                  (act M (((sstar⁻¹ : ℝ) : ℂ) • act (Az z)⁻¹ b))).re := by sorry

end QLSSimOpt
