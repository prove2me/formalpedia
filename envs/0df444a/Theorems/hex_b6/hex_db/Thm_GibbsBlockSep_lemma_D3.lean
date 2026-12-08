-- Prove2me | Theorems.hex_b6.hex_db.Thm_GibbsBlockSep_lemma_D3
-- name    : GibbsBlockSep.lemma_D3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:45.564879+00:00
-- url     : https://prove2.me/theorems/b6dbeb74-bbe4-5d3c-b7cb-094975c62b78
-- title:
--   Lemma D3 — exponentially small subsystem purity of translation-invariant 1D Gibbs states, $\operatorname{tr}(g_{\beta,R}^2)\le e^{-c|R|}$
-- statement:
--   Fix $r\ge2$, a Hermitian operator $h$ on $r$ qubits with $\|h\|_\infty\le1$, and $0\le\beta<\infty$. For every ring of $N\ge r$ qubits, let $H^{(N)}=\sum_{j=1}^Nh_j$ be the translation-invariant Hamiltonian whose terms $h_j$ are the translates of $h$ to the windows $[j,j+r-1]$, and let $g_\beta$ be its Gibbs state. Then there is $c>0$, depending on $h$, $r$ and $\beta$ only, such that
--   $$\operatorname{tr}(g_{\beta,R}^2)\le e^{-c|R|}$$
--   for every such ring and every interval $R$ of it, the full ring included, where $g_{\beta,R}=\operatorname{tr}_{R^c}g_\beta$.
--
--   Differences from the source:
--   - reading: "a local translation-invariant Hamiltonian on a one-dimensional ring" (p. 3: the local terms h_j are translates of one another around the ring) → one Hermitian r-qubit term h with ‖h‖ ≤ 1, r ≥ 2, translated to every window of rings of every size N ≥ r; reason: the paper's standing normalization (p. 2) and the family of rings on which e^{−Ω(|R|)} is meaningful; N ≥ r keeps the translates of h well defined
--   - reading: tr(g²_{β,R}) ≤ e^{−Ω(|R|)} → ∃ c > 0, uniform in N and R, with tr(g²_{β,R}) ≤ e^{−c|R|} (no prefactor); reason: the asymptotic notation has content only uniformly in the system size; the prefactor-free form is the strongest reading and holds since tr(g²_{β,R}) < 1 uniformly for each fixed |R|
--   - encoding: intervals R of the ring → R = cyc N a (a + ℓ − 1) with 1 ≤ ℓ ≤ N, |R| = ℓ; reason: Lean convention; every nonempty interval, including the full ring
--   - encoding: sites 1, …, N of a ring, labels modulo N → Fin N with label z ↦ index (z − 1) mod N (siteOf); cyclic intervals cyc N a b; reason: Lean convention; the same sites and intervals
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, Lemma D3, p. 13

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring
import Definitions.hex_f5.hex_f3.Def_GibbsBlockSep_TranslationInvariant

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

/-- Lemma D3 (arXiv:2609.35973v1, p. 13), exponentially small subsystem purity. For a local
translation-invariant ring Hamiltonian (one Hermitian `r`-qubit term `h`, `‖h‖_∞ ≤ 1`, translated around
rings of every size `N ≥ r`) and a fixed `0 ≤ β < ∞`, there is `c > 0` such that every interval `R` of every
ring satisfies `tr(g_{β,R}²) ≤ e^{-c|R|}`, `g_{β,R} = tr_{R^c} g_β`. -/
theorem lemma_D3 (r : ℕ) (hr : 2 ≤ r) (h : Op r) (hh : h.IsHermitian) (hnorm : opNorm h ≤ 1) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N], r ≤ N → ∀ (a : ℤ) (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ N →
      (Matrix.trace (ptraceOnto (cyc N a (a + ℓ - 1)) (tiGibbs (N := N) r h β) *
        ptraceOnto (cyc N a (a + ℓ - 1)) (tiGibbs (N := N) r h β))).re ≤ Real.exp (-c * ℓ) := by sorry

end GibbsBlockSep
