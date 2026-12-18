-- Prove2me | Theorems.hex_ca.hex_6f.Thm_AtomicOrbitalSim_lemma_16
-- name    : AtomicOrbitalSim.lemma_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:12.060274+00:00
-- url     : https://prove2.me/theorems/ca6f3dc1-a797-53cd-9c2b-134a1454a159
-- title:
--   Lemma 16: $W^{(k)}=\sum w^{(k)}_{\vec p\vec q}W_{p_0q_0}\cdots W_{p_{k+1}q_{k+1}}$ with $W_{pq}\in\{T_{pq}\}\cup\{S_{pq}\}$ and $\|w^{(k)}\|_1=O(8^k(k+1)!N g_d(N)^{k+1})$
-- statement:
--   Fix $d\ge1$, $C>0$ and $k\ge0$. There is $C_k>0$ such that for every $N$, every family of fermionic annihilation operators $a_1,\dots,a_N$ satisfying the CAR on a finite-dimensional space, and all real coefficients $h_{pq}$, $h'_{pqrs}$ with Lemma 11-type row sums $\le Cg_d(N)$ in every index position, the nested commutator (20) of the terms $\{h_{pq}T_{pq}\}_{pq}\cup\{|h'_{pqrs}|T_{pq}T_{rs}\}_{pqrs}$ is of the form
--   $$W^{(k)}=\sum_{\vec p,\vec q}w^{(k)}_{\vec p\vec q}\,W_{p_0q_0}W_{p_1q_1}\cdots W_{p_{k+1}q_{k+1}},\qquad W_{p_iq_i}\in\{T_{pq}\}_{pq}\cup\{S_{pq}\}_{pq},$$
--   with real coefficients whose 1-norm satisfies $\|w^{(k)}\|_1\le C_k\,8^k(k+1)!\,N\,g_d(N)^{k+1}$, i.e. $O(8^k(k+1)!N\log^{k+1}N)$ for $d=1$ and $O(8^k(k+1)!N^{(k+1)\frac{d-1}{d}+1})$ for $d>1$. Here $g_d(N)=\log N$ if $d=1$ and $N^{(d-1)/d}$ if $d>1$.
--
--   Differences from the source:
--   - generalization: the coefficients h_pq and |h'_pqrs| of the Trotter decomposition of H ∈ MESH (Eqs. (11), (19)) → any real h_pq, h'_pqrs whose absolute row sums are ≤ C g_d(N) in every index position (CoeffRowSums); reason: the proof uses the coefficients only through these row sums, which it obtains from Lemma 11 (applied to {|ϕ_p|}, with Unsöld's theorem and the factor 24, p. 15); those coefficients are an instance
--   - generalization: the fermionic operators a_p of the N orbitals → any CAR family a_1, …, a_N of complex matrices on a finite-dimensional space; reason: the claim is algebraic and uses only the CAR; the Jordan-Wigner representation is an instance
--   - generalization: d ∈ {1, 2, 3}, the dimension of the nuclear configuration in ℝ³ → any d ≥ 1; reason: d enters the statement only through g_d in the row-sum hypothesis and in the bound; d ≤ 3 is an instance
--   - reading: W^{(0)} = H with sums over p ≤ q, r ≤ s and the factor 1/2 of Eq. (1) → terms over all ordered pairs (p, q) and quadruples (p, q, r, s), as in the proof's sums Σ_pq, Σ_pqrs; reason: Eq. (1)'s restricted sums are the instance with the coefficients set to 0 off the range and the 1/2 absorbed in h'; the row-sum hypotheses still hold
--   - reading: ‖w^{(k)}‖₁ = O(8^k (k+1)! N g_d(N)^{k+1}) → ∃ C_k > 0 after (d, C, k), before N, the operators and the coefficients, with ‖w‖₁ ≤ C_k 8^k (k+1)! N g_d(N)^{k+1} for every N; reason: the O(·) is asymptotic in N for fixed k, the reading under which the Trotter bound O(α_comm,k t^{k+1}) of [21] is used; the bound is required for every N (at N ≤ 1 it holds trivially; the row sums force zero coefficients for d = 1, and one mode gives commuting terms)
--   - encoding: a coefficient w^{(k)}_{p⃗q⃗} indexed by vectors of orbital indices → a finite list of pairs (real coefficient, list of k + 2 factor codes (T or S, p, q)); the 1-norm is the sum of the absolute coefficients; reason: a representation of the same sum; the existential over representations is the lemma's 'is of the form'
-- source:
--   Günther, Harrow, Sublinear-Depth Quantum Simulation of Electrons with Atomic Orbitals, arXiv:2610.00950v1, Lemma 16, p. 16

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic
import Definitions.hex_9d.hex_b7.Def_AtomicOrbitalSim_Fermion

set_option autoImplicit false

namespace AtomicOrbitalSim

/-- Lemma 16 (arXiv:2610.00950v1, p. 16). Fix `d ≥ 1`,
`C > 0` and `k ≥ 0`. There is `C_k > 0` such that for every `N`, every family of fermionic
annihilation operators `a_1, …, a_N` (CAR) on a finite-dimensional space, and all real coefficients
`h_pq`, `h'_pqrs` with Lemma 11-type row sums `≤ C g_d(N)` in every index position (`g_d(N) = log N`
if `d = 1`, `N^{(d−1)/d}` if `d > 1`), the nested commutator Eq. (20) of the terms
`{h_pq T_pq} ∪ {|h'_pqrs| T_pq T_rs}` is of the form
`W^{(k)} = Σ_{p⃗,q⃗} w^{(k)}_{p⃗q⃗} W_{p_0q_0} W_{p_1q_1} ⋯ W_{p_{k+1}q_{k+1}}` (a finite list of real coefficients times
products of exactly `k + 2` operators `W_{p_iq_i} ∈ {T_pq} ∪ {S_pq}`), with coefficient 1-norm
`‖w^{(k)}‖₁ ≤ C_k 8^k (k+1)! N g_d(N)^{k+1}`, i.e. `O(8^k (k+1)! N log^{k+1} N)` for `d = 1` and
`O(8^k (k+1)! N^{(k+1)(d−1)/d + 1})` for `d > 1`. -/
theorem lemma_16 (d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ Ck : ℝ, 0 < Ck ∧
      ∀ (N : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (a : Fin N → Matrix ι ι ℂ),
        IsCARFamily a →
        ∀ (h : Fin N → Fin N → ℝ) (h' : Fin N → Fin N → Fin N → Fin N → ℝ),
          CoeffRowSums d C h h' →
          ∃ terms : List (ℝ × List (Bool × Fin N × Fin N)),
            (∀ t ∈ terms, t.2.length = k + 2) ∧
            nestedComm a h h' k =
              (terms.map (fun t => ((t.1 : ℝ) : ℂ) • (t.2.map (factorOp a)).prod)).sum ∧
            (terms.map (fun t => |t.1|)).sum ≤
              Ck * 8 ^ k * (Nat.factorial (k + 1) : ℝ) * N * gd d N ^ (k + 1) := by sorry

end AtomicOrbitalSim
