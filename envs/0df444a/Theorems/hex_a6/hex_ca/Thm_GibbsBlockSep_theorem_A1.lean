-- Prove2me | Theorems.hex_a6.hex_ca.Thm_GibbsBlockSep_theorem_A1
-- name    : GibbsBlockSep.theorem_A1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:31:23.109839+00:00
-- url     : https://prove2.me/theorems/a6cab6e6-8921-55b5-8f29-106278e33268
-- title:
--   Theorem A1 — two-sided entanglement bulk decomposition $e^{-\beta H}=Me^{-\beta H\setminus k}X$ on the ring
-- statement:
--   Let $H$ be a geometrically $r$-local Hamiltonian on a ring of $N$ qubits, $k$ a site, $0<\gamma<1$ and $0<\beta<\infty$. Then
--   $$e^{-\beta H}=M\,e^{-\beta H\setminus k}\,X,$$
--   where:
--   * $M$ is supported on the $m$ sites around $k$, $\operatorname{supp}M\subseteq[k-(m-1)/2,k+(m-1)/2]$ (modulo $N$; the whole ring when $m\ge N$);
--   * $m$ is $\exp[r\tilde\beta(20/\gamma)^{2r}]$ rounded up to an odd integer, $\tilde\beta=\max(1,\beta)$;
--   * $H\setminus k$ is $H$ with all local terms acting on qubit $k$ removed;
--   * $X$ is a QPI with decay $\gamma$ anchored at $k$ (Definition A1, cyclic windows).
--
--   $M$ and $X$ are arbitrary operators.
--
--   Differences from the source:
--   - reading: H = Σ_j h_j is a Hamiltonian with local terms h_j (Hermiticity of the individual terms is not stated) → every local term h_j is Hermitian (RingHam.hermitian); reason: the local terms of a Hamiltonian are physical interactions; the restrictions H_Λ, H\k, H_{Λ\b} that the paper exponentiates and orders in the Loewner sense are only Hamiltonians when the terms are Hermitian
--   - reading: a local term "acting on" / "whose support includes" site k → h_j is removed iff k lies in its window [j, j + r − 1]; reason: supp(h_j) = [j, j+r−1] is how the paper specifies the terms (p. 2); this is the reading under which H\k and H_{Λ\b} split into independent pieces, as the proofs use
--   - reading: m = exp[rβ̃(20/γ)^{2r}] "rounded up to be an odd integer" → mParam r β γ: the least odd natural number ≥ exp[rβ̃(20/γ)^{2r}]; reason: the smallest admissible rounding; any larger odd m gives a weaker support condition
--   - encoding: sites 1, …, N of a ring, labels modulo N → Fin N with label z ↦ index (z − 1) mod N (siteOf); cyclic intervals cyc N a b; reason: Lean convention; the same sites and intervals
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, Theorem A1, p. 6

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring
import Definitions.hex_15.hex_19.Def_GibbsBlockSep_Hamiltonian
import Definitions.hex_a2.hex_a5.Def_GibbsBlockSep_QPI

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

/-- Theorem A1 (arXiv:2609.35973v1, p. 6), two-sided entanglement bulk decomposition. For every
geometrically `r`-local ring Hamiltonian, every site `k`, `0 < γ < 1` and `0 < β < ∞`:
`e^{-βH} = M e^{-βH\k} X` with `supp(M) ⊆ [k - (m-1)/2, k + (m-1)/2]`,
`m = exp[r β̃ (20/γ)^{2r}]` rounded up to an odd integer, and `X` a QPI with decay `γ` anchored at `k`. -/
theorem theorem_A1 (N r : ℕ) [NeZero N] (H : RingHam N r) (k : Fin N) (γ β : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ : 0 < β) :
    ∃ M X : Op N,
      IsSupportedOn M (cyc N ((k.val : ℤ) + 1 - ((mParam r β γ : ℤ) - 1) / 2)
        ((k.val : ℤ) + 1 + ((mParam r β γ : ℤ) - 1) / 2) : Set (Fin N)) ∧
      IsQPI γ ((k.val : ℤ) + 1) X ∧
      expNeg β H.ham = M * expNeg β (H.hamMinusSite k) * X := by sorry

end GibbsBlockSep
