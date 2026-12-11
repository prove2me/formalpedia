-- Prove2me | Theorems.hex_a3.hex_e0.Thm_DaviesMFHeis_corollary_A_3
-- name    : DaviesMFHeis.corollary_A_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:32.651623+00:00
-- url     : https://prove2.me/theorems/a3e0a6c5-b7b1-5e9c-83d3-658e52973704
-- title:
--   Corollary A.3 — invariant subspaces with no common irreducible type are orthogonal
-- statement:
--   **Corollary A.3.** Let $R$ be a unitary representation of a group $G$ on a finite-dimensional complex inner-product space $V$, and let $W$, $U$ be invariant subspaces such that no irreducible invariant subspace of $W$ is equivalent to an irreducible invariant subspace of $U$ (for instance $W=V_s^{\oplus m_s}$ consists of irreps of a single type $s$ and $U=\bigoplus_{s'\ne s}V_{s'}^{\oplus m_{s'}}$). Then
--
--   $$U\subseteq W^\perp .$$
--
--   The paper uses it to split $\mathcal B(\mathcal H)$ into orthogonal symmetry sectors.
--
--   **Formalization Note** Two invariant subspaces are equivalent when an invertible linear map from one onto the other commutes with the action.
--
--   Differences from the source:
--   - generalization: W = V_s^{⊕m_s} of a single type s and U = ⊕_{s'≠s} V_{s'}^{⊕m_{s'}} → any invariant W, U such that no irreducible invariant subspace of W is equivalent to one of U; reason: the printed pair satisfies this hypothesis (every irreducible subspace of W is ≅ V_s, every irreducible subspace of U is ≅ some V_{s'}, s' ≠ s), so the printed statement is the special case
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Corollary A.3, p. 26

import Definitions.hex_29.hex_04.Def_DaviesMFHeis_Rep

open Set

namespace DaviesMFHeis

/-- **Corollary A.3** (p. 26). If no irreducible invariant subspace of the invariant subspace `W` is
equivalent to an irreducible invariant subspace of the invariant subspace `U` (e.g. `W = V_s^{⊕m_s}`
and `U = ⊕_{s' ≠ s} V_{s'}^{⊕m_{s'}}`), then `U ⊆ W^⊥`. -/
theorem corollary_A_3 {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (R : Representation ℂ G V) (hR : RepGQML.IsUnitaryRep R)
    (W U : Submodule ℂ V) (hW : IsInvariant R W) (hU : IsInvariant R U)
    (hWU : ∀ W₁ ≤ W, ∀ U₁ ≤ U, IsIrreducibleSub R W₁ → IsIrreducibleSub R U₁ →
      ¬ SubEquivalent R W₁ U₁) :
    U ≤ Wᗮ := by sorry

end DaviesMFHeis
