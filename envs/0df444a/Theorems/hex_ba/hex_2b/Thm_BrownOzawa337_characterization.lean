-- Prove2me | Theorems.hex_ba.hex_2b.Thm_BrownOzawa337_characterization
-- name    : BrownOzawa337.characterization
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:06.98236+00:00
-- url     : https://prove2.me/theorems/ba2b9e3a-59bc-5eb9-b7c5-4dff14417e01
-- title:
--   The extension property characterises the maximal completion
-- statement:
--   Let $A, B, C, D$ be (possibly non-unital) C\*-algebras in one universe, and let $j : A \odot B \to D$ be a \*-homomorphism from the algebraic tensor product. Assume $j$ has dense range. Then `IsMaxCompletion j` holds if and only if every \*-homomorphism $\pi$ from $A \odot B$ into a C\*-algebra $E$ (same universe) has exactly one \*-homomorphic extension $\psi : D \to E$ with $\psi \circ j = \pi$. `IsMaxCompletion j` means: $j$ has dense range, and for every $x \in A \odot B$, $\|j(x)\|$ is the least upper bound of $\{\|\rho(x)\|\}$ over all \*-homomorphisms $\rho$ from $A \odot B$ into C\*-algebras (of the same universe), i.e. $\|j(x)\|$ is the maximal C\*-norm $\|x\|_{\max}$ and $D$ is $A \otimes_{\max} B$.
--
--   _Role:_ converse of Proposition 3.3.7 (universal property of the maximal tensor product).
--
--   Source: N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008, Proposition 3.3.7. Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008, Proposition 3.3.7

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Definitions.hex_a9.hex_8f.Def_BrownOzawa_BrownOzawa337

open BrownOzawa337
open scoped TensorProduct CStarAlgebra
open Topology
universe u
variable {A B D C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra C]
variable {j : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D} (h : IsMaxCompletion j)
include h
omit h in

theorem BrownOzawa337.characterization (hd : DenseRange j) :
    IsMaxCompletion j ↔ ∀ (E : Type u) [NonUnitalCStarAlgebra E]
      (π : A ⊗[ℂ] B →⋆ₙₐ[ℂ] E), ∃! ψ : D →⋆ₙₐ[ℂ] E, ∀ x, ψ (j x) = π x := by sorry
