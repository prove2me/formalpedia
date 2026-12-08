-- Prove2me | Theorems.hex_7a.hex_da.Thm_GibbsBlockSep_lemma_A2
-- name    : GibbsBlockSep.lemma_A2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:29:47.633502+00:00
-- url     : https://prove2.me/theorems/7adaa6d7-024c-58b8-ae3b-dd4a5f21d41e
-- title:
--   Lemma A2 — $\tilde C_\beta^{-1}e^{-\beta H_{\Lambda\setminus b}}\preceq e^{-\beta H_\Lambda}\preceq\tilde C_\beta e^{-\beta H_{\Lambda\setminus b}}$, $\tilde C_\beta=\exp(\exp(40\tilde\beta r^2))$
-- statement:
--   Let $H$ be a geometrically $r$-local ring Hamiltonian and $0\le\beta<\infty$. Let $\Lambda$ be either an interval $[a,c]$ of the ring with $a<b<c$ (at most $N$ sites) or the full ring with any site $b$. Then
--   $$\tilde C_\beta^{-1}e^{-\beta H_{\Lambda\setminus b}}\preceq e^{-\beta H_\Lambda}\preceq\tilde C_\beta\,e^{-\beta H_{\Lambda\setminus b}},\qquad\tilde C_\beta=\exp(\exp(40\tilde\beta r^2)),$$
--   where:
--   * $H_\Lambda$ consists of the terms whose window lies in $\Lambda$;
--   * $H_{\Lambda\setminus b}$ removes from $H_\Lambda$ all interactions whose support includes site $b$;
--   * all operators act on the whole ring.
--
--   Differences from the source:
--   - reading: H = Σ_j h_j is a Hamiltonian with local terms h_j (Hermiticity of the individual terms is not stated) → every local term h_j is Hermitian (RingHam.hermitian); reason: the local terms of a Hamiltonian are physical interactions; the restrictions H_Λ, H\k, H_{Λ\b} that the paper exponentiates and orders in the Loewner sense are only Hamiltonians when the terms are Hermitian
--   - reading: a local term "acting on" / "whose support includes" site k → h_j is removed iff k lies in its window [j, j + r − 1]; reason: supp(h_j) = [j, j+r−1] is how the paper specifies the terms (p. 2); this is the reading under which H\k and H_{Λ\b} split into independent pieces, as the proofs use
--   - encoding: Λ = [a, c] (possibly including the full ring), a < b < c → Λ = cyc N a c with a < b < c and c − a < N (b = siteOf N b), or Λ = the whole ring and b any site; reason: an interval of the ring has at most N sites; "a < b < c" is the position of b strictly inside it
--   - encoding: sites 1, …, N of a ring, labels modulo N → Fin N with label z ↦ index (z − 1) mod N (siteOf); cyclic intervals cyc N a b; reason: Lean convention; the same sites and intervals
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, Lemma A2, p. 7

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring
import Definitions.hex_15.hex_19.Def_GibbsBlockSep_Hamiltonian

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

/-- Lemma A2 (arXiv:2609.35973v1, p. 7). For an interval `Λ = [a, c]` of the ring (possibly the full ring)
and `a < b < c`: `C̃_β^{-1} e^{-βH_{Λ\b}} ⪯ e^{-βH_Λ} ⪯ C̃_β e^{-βH_{Λ\b}}` with
`C̃_β = exp(exp(40 β̃ r²))`. -/
theorem lemma_A2 (N r : ℕ) [NeZero N] (H : RingHam N r) (β : ℝ) (hβ : 0 ≤ β) (Λ : Finset (Fin N)) (b : Fin N) (hΛ : Λ = Finset.univ ∨ ∃ a bl c : ℤ, a < bl ∧ bl < c ∧ c - a < (N : ℤ) ∧ Λ = cyc N a c ∧ b = siteOf N bl) :
    LoewnerLE ((((Ctilde r β)⁻¹ : ℝ) : ℂ) • expNeg β (H.hamRegionMinus Λ b)) (expNeg β (H.hamRegion Λ)) ∧
      LoewnerLE (expNeg β (H.hamRegion Λ)) (((Ctilde r β : ℝ) : ℂ) • expNeg β (H.hamRegionMinus Λ b)) := by sorry

end GibbsBlockSep
