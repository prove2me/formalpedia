-- Prove2me | Theorems.hex_cc.hex_3f.Thm_BosonAntiConc_lemma_1_A
-- name    : BosonAntiConc.lemma_1_A
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:26.150486+00:00
-- url     : https://prove2.me/theorems/cc3f70a8-3421-5c92-a2d3-5fcd0a5d9d29
-- title:
--   Lemma 1 (Appendix A) — an intertwiner from an irrep into a multiplicity-free sum is a multiple of an isomorphism onto one summand
-- statement:
--   Let $G$ be a group, $W$ and $V$ finite-dimensional complex vector spaces, $\rho:G\to\mathrm{GL}(W)$ an irreducible representation and $R:G\to\mathrm{GL}(V)$ a representation that decomposes as an internal direct sum
--   $$V=\bigoplus_{r=0}^{K}V_r$$
--   of $K+1$ irreducible invariant subspaces that are pairwise inequivalent (multiplicity free). Let $T:W\to V$ be a non-zero intertwiner, $T\circ\rho(g)=R(g)\circ T$ for all $g\in G$.
--
--   Then there is an index $r\in\{0,\dots,K\}$ such that
--
--   1. $W$ is equivalent to $V_{r'}$ only for $r'=r$ (uniqueness), and
--   2. there are a $G$-equivariant linear isomorphism $\tilde T:W\to V_r$ and a scalar $c\in\mathbb C$ with $T=c\,\tilde T$ (as maps into $V$).
--
--   This is the Schur-type lemma used to identify the image of an equivariant map in the multiplicity-free decomposition of $W_n$.
--
--   **Formalization Note** Irreducibility, equivalence and invariance are the predicates of the `RepBasics` definitions applied to the families $g\mapsto\rho(g)$, $g\mapsto R(g)$; $W$ is viewed as its own top subspace. The components are indexed by `Fin (K+1)`, i.e. by $\{0,\dots,K\}$ as in (A4).
--
--   Differences from the source:
--   - generalization: G a compact group → G an arbitrary group acting on finite-dimensional complex spaces W and V; reason: the proof uses only Schur's lemma for finite-dimensional complex representations; a compact group with the paper's finite-dimensional decomposition (A4) is a special case
--   - reading: W is isomorphic to V_r through an isomorphism T̃ → T̃ is a G-equivariant linear isomorphism W ≃ V_r; reason: isomorphism of representations, as in the proof (Eqs. (A7), (A9))
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Appendix A, Lemma 1, pp. 14–15 (Eqs. (A4)–(A5))

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics

namespace BosonAntiConc

/-- **Lemma 1 (Appendix A)** (arXiv:2604.14323v1, Lemma 1, pp. 14–15). Let `R` be a
representation of a group `G` on a finite-dimensional complex space `V` that is the internal
direct sum of `K + 1` pairwise inequivalent irreducible invariant subspaces `V_0, …, V_K`
(multiplicity free), let `ρ` be an irreducible representation of `G` on a finite-dimensional
space `W`, and let `T : W → V` be a non-zero intertwiner, `T ∘ ρ(g) = R(g) ∘ T`. Then there is a
unique index `r` such that `W` is isomorphic to `V_r`, through a `G`-equivariant isomorphism
`T̃ : W → V_r`, and `T` is a scalar multiple of `T̃`. -/
theorem lemma_1_A {G : Type*} [Group G] {W V : Type*}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G W) (R : Representation ℂ G V)
    (hρ : IsIrreducibleRep (fun g => ρ g))
    (K : ℕ) (Vr : Fin (K + 1) → Submodule ℂ V)
    (hirr : ∀ r, IsIrreducibleSub (fun g => R g) (Vr r))
    (hineq : ∀ r s, r ≠ s → ¬ SubEquivalent (fun g => R g) (fun g => R g) (Vr r) (Vr s))
    (hdec : DirectSum.IsInternal Vr)
    (T : W →ₗ[ℂ] V) (hT : IsIntertwiner (fun g => ρ g) (fun g => R g) T) (hT0 : T ≠ 0) :
    ∃ r : Fin (K + 1),
      (∀ r' : Fin (K + 1),
          SubEquivalent (fun g => ρ g) (fun g => R g) (⊤ : Submodule ℂ W) (Vr r') → r' = r) ∧
      ∃ Tt : (⊤ : Submodule ℂ W) ≃ₗ[ℂ] Vr r,
        IsEquivariantEquiv (fun g => ρ g) (fun g => R g) Tt ∧
        ∃ c : ℂ, ∀ w : W, T w = c • ((Tt ⟨w, Submodule.mem_top⟩ : Vr r) : V) := by sorry

end BosonAntiConc
