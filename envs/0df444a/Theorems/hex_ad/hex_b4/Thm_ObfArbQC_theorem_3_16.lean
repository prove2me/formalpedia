-- Prove2me | Theorems.hex_ad.hex_b4.Thm_ObfArbQC_theorem_3_16
-- name    : ObfArbQC.theorem_3_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:35.678705+00:00
-- url     : https://prove2.me/theorems/adb4f978-573d-5f5d-a43f-eecc30c59740
-- title:
--   Theorem 3.16: S-preserving strong PRUs from post-quantum one-way functions, for every $d=n^{\omega(1)}$
-- statement:
--   Assume post-quantum one-way functions exist. Let $d=d(n)$ satisfy $d(n)\le 2^n$ and $d=n^{\omega(1)}$, and let $S=\mathrm{span}\{|x\rangle:x\in\{0,1\}^n\setminus[d]\}$. Then there is an $S$-preserving strong pseudorandom unitary (Definition 3.2): a keyed family $\{\mathsf{spsPRU}_k\}$ of $n$-qubit unitaries that is efficiently implementable, satisfies $\mathsf{spsPRU}_k|v\rangle=|v\rangle$ for all $v\in S$, and for every polynomial-time adversary with forward and inverse queries in any order
--   $$\Big|\Pr_{k}\big[1\leftarrow\mathcal A^{\mathsf{spsPRU}_k,\mathsf{spsPRU}_k^\dagger}\big]-\Pr_{U\leftarrow\mu^{\mathsf{Haar}}_{S^\perp}}\big[1\leftarrow\mathcal A^{U,U^\dagger}\big]\Big|\le\mathsf{negl}(n).$$
--
--   With $d=2^n$ this is the strong PRU of [MH25]; Construction 2 uses it with $d=2^{m'}-2^n$, where it hides the circuit's input subspace.
--
--   Differences from the source:
--   - reading: d = n^{ω(1)} → for every c, n^c ≤ d(n) for all sufficiently large n; reason: the standard meaning of superpolynomial
--   - reading: a poly(n)-time quantum circuit that, given any k, implements spsPRU_k up to an inverse-exponential error → a uniform polynomial-time generator, on input (1^n, d(n) in binary, k), outputs a Clifford+T circuit within diamond distance 2^{-n} of spsPRU_k; reason: the subspace S is part of the object, so the circuit may depend on d(n); 2^{-n} is the inverse-exponential bound the construction reaches for any exponent
--   - encoding: key set K → keys are bit strings of polynomially bounded length κ(n), sampled uniformly; reason: Construction 1 uses K = {0,1}^{3n}; a key must be readable in polynomial time
--   - reading: QPT adversary → non-uniform family of polynomial-size Clifford+T circuits; the assumption is against the same class; reason: the paper does not fix uniformity; non-uniform adversaries with non-uniform security assumptions is the standard pairing and the one under which non-uniform circuit families Q can be handled
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Theorem 3.16 and Construction 1, pp. 22-23 (PDF 22-23)

import Mathlib
import Definitions.hex_f3.hex_c3.Def_ObfArbQC_SPRU_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-- **Theorem 3.16** (arXiv:2601.08969v2, p. 22): assuming post-quantum one-way functions, there is an
`S`-preserving strong pseudorandom unitary (Definition 3.2) for `S = span{|x⟩}_{x ∈ {0,1}^n ∖ [d]}` and
any `d = n^{ω(1)}` (with `d(n) ≤ 2^n`). -/
theorem theorem_3_16 (hOWF : PQOWFExist) (d : ℕ → ℕ) (hd : SuperPoly d)
    (hdn : ∀ n, d n ≤ 2 ^ n) : ∃ P : SPSPRU, IsSPSPRU d P := by sorry

end ObfArbQC
