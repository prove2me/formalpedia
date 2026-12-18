-- Prove2me | Theorems.hex_8a.hex_ff.Thm_ChoiAlmostIID_proposition_3
-- name    : ChoiAlmostIID.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:41.324842+00:00
-- url     : https://prove2.me/theorems/8aff443b-49a9-5ac3-b761-6f3b4f6b99a0
-- title:
--   Proposition 3 (output Wasserstein distance for bounded entanglement depth), Eq. (68) — $\le4\sqrt{\ell r/n}$
-- statement:
--   Let $n\ge1$, $0\le r\le n$ and $1\le\ell\le n$ be integers, and let $\mathrm{SEP}_\ell(A_1:\dots:A_n)$ be the convex hull of the pure states $\psi_{A^n}$ that factorize, $|\psi\rangle=\bigotimes_j|\psi_j\rangle_{A_{I_j}}$, over some partition $[n]=I_1\sqcup\dots\sqcup I_M$ with $|I_j|\le\ell$ (67). If $\mathcal N$ is an $(n\ r)$-Choi-almost-iid channel along $\Phi$, then
--   $$\frac1n\sup_{\rho\in\mathrm{SEP}_\ell(A_1:\dots:A_n)}\|\mathcal N(\rho)-\Phi^{\otimes n}(\rho)\|_{W_1}\le4\sqrt{\ell r/n},$$
--   with $\|\cdot\|_{W_1}$ the quantum Wasserstein norm of order 1 of De Palma, Marvian, Trevisan and Lloyd [29] with respect to the output systems $B_1,\dots,B_n$: $\|X\|_{W_1}=\tfrac12\min\{\sum_i\|X^{(i)}\|_1:X=\sum_iX^{(i)},\ X^{(i)}$ Hermitian, $\mathrm{Tr}_{B_i}X^{(i)}=0\}$.
--
--   Differences from the source:
--   - encoding: finite-dimensional (nonzero) Hilbert spaces A, B, E and their n-fold tensor products → C^a for a finite nonempty index type a; A^n indexed by Fin n -> a; composite sites (BE)^n by Fin n -> b x e; reason: Lean convention; nonzero dimension is presupposed by |Omega>, J(.) and <.,.>_nHS (Section 2), so only undefined cases are excluded
--   - encoding: channels: completely positive trace-preserving linear maps → maps with a finite Choi-Kraus decomposition (the published WildeQIT.QChannel); reason: Choi-Kraus theorem: in finite dimension these are exactly the CPTP maps
--   - reading: ||.||_{W1}: the quantum Wasserstein distance of order 1 of [29] (not restated in the paper) → the W1 norm of [29] (Definition 7 / Proposition 2 there): (1/2) min sum_i ||X^(i)||_1 over Hermitian decompositions with Tr_{B_i} X^(i) = 0, valued in [0, infinity]; reason: the paper cites [29] for the norm; its proof (B17) uses [29, Proposition 5] with this normalization; ENNReal makes an operator without a decomposition infinite rather than 0
--   - encoding: real-valued supremum (1/n) sup_rho ||.||_{W1} <= 4 sqrt(l r / n) → the same inequality in [0, infinity] (iSup in ENNReal, right side ENNReal.ofReal); reason: the supremum of nonnegative values; ENNReal avoids the junk real sSup of an unbounded set and changes no instance
-- source:
--   arXiv:2610.00442v1, Proposition 3, p. 15

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID
import Definitions.hex_a5.hex_2e.Def_ChoiAlmostIID_Wasserstein

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-- Proposition 3, Eqs. (67)-(68), p. 15 (output Wasserstein distance for bounded entanglement
depth): for integers `n ≥ 1`, `0 ≤ r ≤ n`, `1 ≤ ℓ ≤ n` and an `(n r)`-Choi-almost-iid channel `𝒩`
along `Φ`, `(1/n) sup_{ρ ∈ SEP_ℓ(A_1 : ⋯ : A_n)} ‖𝒩(ρ) − Φ^{⊗n}(ρ)‖_{W₁} ≤ 4 √(ℓ r / n)`, with
`‖·‖_{W₁}` the norm of [29] with respect to the output systems `B_1, …, B_n`. -/
theorem proposition_3 {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ)
    (n r ℓ : ℕ) (hn : 1 ≤ n) (hr : r ≤ n) (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    (N : SupOp (Fin n → a) (Fin n → b)) (hN : IsChoiAlmostIID n r Φ N) :
    (1 / (n : ℝ≥0∞)) * ⨆ ρ ∈ SEP (a := a) n ℓ, W1 (N ρ - tensorPowMap Φ n ρ) ≤
      ENNReal.ofReal (4 * Real.sqrt ((ℓ : ℝ) * r / n)) := by sorry

end ChoiAlmostIID
