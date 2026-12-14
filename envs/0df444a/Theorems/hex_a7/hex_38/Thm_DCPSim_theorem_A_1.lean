-- Prove2me | Theorems.hex_a7.hex_38.Thm_DCPSim_theorem_A_1
-- name    : DCPSim.theorem_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:44.389311+00:00
-- url     : https://prove2.me/theorems/a7386f08-220e-52e4-b2b6-b8e285bab0b6
-- title:
--   Theorem A.1 — weighted form (A.1) ⟺ parity-sum form (A.2) for $\mathbb Z_{2^k}$-valued functions
-- statement:
--   Let $k\ge1$. A function $q:\mathbb F_2^n\to\mathbb Z_{2^k}$ can be written in the weighted form $q(x)=c_\emptyset+\sum_{\emptyset\ne A\subseteq[n],|A|\le k}2^{|A|-1}c_Ax_A \pmod{2^k}$ (A.1) if and only if it can be written as a sum of parity functions $q(x)=a_0+\sum_{u\ne0}a_u\langle u,x\rangle\pmod{2^k}$ (A.2). A coefficient $c_A$ with $A\ne\emptyset$ only matters modulo $2^{k-|A|+1}$: two coefficients congruent modulo $2^{k-|A|+1}$ give the same term $2^{|A|-1}c_A$. For $k=3$ the weighted form is exactly the form (2.3) of Definition 2 ($d,a_i\in\mathbb Z_8$, $b_{ij}\in\mathbb Z_4$, $c_{ijk}\in\mathbb Z_2$).
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
--   - reading: 'c_A only matters modulo 2^{k−|A|+1}' → c ≡ c' (mod 2^{k−|A|+1}) implies 2^{|A|−1}c = 2^{|A|−1}c' in Z_{2^k}; reason: the precise content of 'only matters'
--   - reading: 'for k = 3, the weighted form is c_∅ + Σc_ix_i + 2Σc_ijx_ix_j + 4Σc_ijℓx_ix_jx_ℓ' → 3rd-order phase polynomials (A.1) coincide with Definition 2's class (b_ij ∈ Z_4, c_ijk ∈ Z_2); reason: this is how Definition 2 and Appendix A are identified on p. 4 ('we therefore use the terms interchangeably')
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Theorem A.1, p. 24

import Mathlib
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly

namespace DCPSim

/-- arXiv:2610.06811v1, Theorem A.1, p. 24 (equivalent forms of phase polynomials).
For `k ≥ 1`, a function `q : 𝔽₂ⁿ → ℤ_{2^k}` has the weighted form (A.1) iff it has the
parity-sum form (A.2); a coefficient `c_A` (`A ≠ ∅`, `|A| ≤ k`) of (A.1) only matters modulo
`2^{k−|A|+1}`; and for `k = 3` the weighted form is the form of Definition 2. -/
theorem theorem_A_1 {n : ℕ} (k : ℕ) (hk : 1 ≤ k) :
    (∀ q : Bits n → ZMod (2 ^ k), IsWeightedPP k q ↔ IsParityPP k q) ∧
    (∀ A : Finset (Fin n), A ≠ ∅ → A.card ≤ k → ∀ c c' : ZMod (2 ^ k),
      (c.val : ℤ) ≡ (c'.val : ℤ) [ZMOD (2 ^ (k - A.card + 1) : ℤ)] →
        (2 : ZMod (2 ^ k)) ^ (A.card - 1) * c = (2 : ZMod (2 ^ k)) ^ (A.card - 1) * c') ∧
    (∀ q : Bits n → ZMod 8, IsPhasePolyK 3 q ↔ IsThirdOrderPP q) := by sorry

end DCPSim
