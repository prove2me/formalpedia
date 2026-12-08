-- Prove2me | Theorems.hex_69.hex_ff.Thm_BipartiteQS_SchurWeyl_theorem_1_14
-- name    : BipartiteQS.SchurWeyl.theorem_1_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:03:51.748618+00:00
-- url     : https://prove2.me/theorems/69ff46d4-15f3-5d76-b56a-5ff88f9d0a02
-- title:
--   Theorem 1.14 — $\frac{f^\lambda}{k!}e_T$ is a minimal projection for $V_\lambda$, and the $V_\lambda$, $\lambda\vdash k$, are a complete set of irreducible representations of $S_k$
-- statement:
--   Let $T$ be a standard Young tableau of frame $\lambda\vdash k$. Let $V_\lambda$ be an irreducible representation of $S_k$ associated with $e_T$ ($V_\lambda(e_T)\ne0$, Theorem 1.3), and $f^\lambda=\dim V_\lambda$. Then:
--
--   - such a $V_\lambda$ exists, and $\frac{f^\lambda}{k!}e_T$ is a minimal projection;
--   - $V_\lambda$ does not depend on the choice of the standard tableau $T$ of frame $\lambda$;
--   - standard tableaux of different frames give inequivalent representations;
--   - every irreducible representation of $S_k$ is a $V_\lambda$ for some $\lambda\vdash k$.
--
--   So the $V_\lambda$, $\lambda\vdash k$, form a complete set of irreducible representations of $S_k$.
--
--   Differences from the source:
--   - reading: “minimal projection associated with the irreducible representation V_λ, where dim V_λ = f^λ”; “the V_λ’s form a complete set” → for every irreducible ρ with ρ(e_T) ≠ 0 (and one exists), (dim ρ / k!) e_T is a minimal projection; ρ(e_T) ≠ 0 does not depend on T within a frame, never holds for two frames at once, and holds for some T of some frame for every irreducible ρ; reason: f^λ is defined as dim V_λ (p. 11) and association is the correspondence of Theorem 1.3; “complete set” means pairwise inequivalent and exhaustive
--   - encoding: representations of G on finite-dimensional complex vector spaces → Representation ℂ G V on V : Type with [FiniteDimensional ℂ V]; reason: Lean convention (universe 0); every finite-dimensional complex representation is isomorphic to one on such a type
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 1.14, p. 13

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra
import Definitions.hex_63.hex_78.Def_BipartiteQS_SchurWeyl_TensorActions
import Definitions.hex_61.hex_97.Def_BipartiteQS_SchurWeyl_Young

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl

open Matrix
open scoped Kronecker

/-- **Theorem 1.14** (Christandl, arXiv:quant-ph/0604183v1, p. 13). Let `T` be a standard Young
tableau of frame `λ ⊢ k`, and let `V_λ` be the irreducible representation of `S_k` associated with
`e_T` (`V_λ(e_T) ≠ 0`, Theorem 1.3), `f^λ = dim V_λ`. Then such a `V_λ` exists and
`(f^λ/k!) e_T` is a minimal projection associated with it. `V_λ` does not depend on the choice of
the standard tableau `T` of frame `λ`, the `V_λ` for different frames are inequivalent, and the
`V_λ`, `λ ⊢ k`, form a complete set of irreducible representations of `S_k`. -/
theorem theorem_1_14 (k : ℕ) :
    -- `V_λ` exists and `(f^λ/k!) e_T` is a minimal projection
    (∀ (fr : Frame k k) (T : StdTableau fr),
      (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
          (ρ : Representation ℂ (Equiv.Perm (Fin k)) V),
          ρ.IsIrreducible ∧ AssociatedWith ρ (youngSym T.1)) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ (Equiv.Perm (Fin k)) V),
        ρ.IsIrreducible → AssociatedWith ρ (youngSym T.1) →
          IsMinimalProjection
            (((Module.finrank ℂ V : ℂ) / (Nat.factorial k : ℂ)) • youngSym T.1)) ∧
    -- `V_λ` depends only on the frame
    (∀ (fr : Frame k k) (T T' : StdTableau fr)
      (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (Equiv.Perm (Fin k)) V), ρ.IsIrreducible →
        (AssociatedWith ρ (youngSym T.1) ↔ AssociatedWith ρ (youngSym T'.1))) ∧
    -- different frames give inequivalent representations
    (∀ fr fr' : Frame k k, fr ≠ fr' → ∀ (T : StdTableau fr) (T' : StdTableau fr')
      (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (Equiv.Perm (Fin k)) V), ρ.IsIrreducible →
        AssociatedWith ρ (youngSym T.1) → ¬ AssociatedWith ρ (youngSym T'.1)) ∧
    -- completeness
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (Equiv.Perm (Fin k)) V), ρ.IsIrreducible →
        ∃ (fr : Frame k k) (T : StdTableau fr), AssociatedWith ρ (youngSym T.1)) := by sorry

end BipartiteQS.SchurWeyl
