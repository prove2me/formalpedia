-- Prove2me | Theorems.hex_4f.hex_71.Thm_BipartiteQS_SchurWeyl_theorem_1_9
-- name    : BipartiteQS.SchurWeyl.theorem_1_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:02:14.67053+00:00
-- url     : https://prove2.me/theorems/4f7162ff-4537-5774-99fc-0c5ea700cc1f
-- title:
--   Theorem 1.9 — a representation of $U(d)$ is irreducible iff the corresponding (holomorphic) representation of $GL(d)$ is
-- statement:
--   Let $\rho$ be a finite-dimensional holomorphic representation of $GL(d)$: a homomorphism into $n\times n$ matrices whose entries are holomorphic in the entries of $g$. This is the representation of $GL(d)$ corresponding to the representation of $U(d)$ obtained by restricting $\rho$ (complexification, §1.3.2–1.3.3). Then the restriction of $\rho$ to $U(d)$ is irreducible if and only if $\rho$ is irreducible.
--
--   Differences from the source:
--   - reading: “the corresponding representation of GL(d)” → ρ a holomorphic finite-dimensional representation of GL(d), compared with its restriction to U(d); reason: §1.3.2–1.3.3 obtain the GL(d) representation by complexification, which gives exactly the holomorphic extension; for non-holomorphic representations the equivalence fails (g ↦ g ⊗ ḡ is irreducible for GL(d) but its restriction u ⊗ ū to U(d) fixes ∑ e_i ⊗ e_i)
--   - encoding: representations on finite-dimensional spaces → homomorphisms into n × n complex matrices, viewed as representations on ℂ^n; reason: choice of basis; same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 1.9, p. 8

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra
import Definitions.hex_63.hex_78.Def_BipartiteQS_SchurWeyl_TensorActions

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl

open Matrix

/-- **Theorem 1.9** (Christandl, arXiv:quant-ph/0604183v1, p. 8, cited from [CSM95, ch. 12]).
A representation of `U(d)` is irreducible if and only if the corresponding representation of
`GL(d)` is irreducible: for every finite-dimensional holomorphic representation `ρ` of `GL(d)`
(the complexification of its restriction to `U(d)`, §1.3.2–1.3.3), the restriction of `ρ` to
`U(d)` is irreducible iff `ρ` is irreducible. -/
theorem theorem_1_9 (d n : ℕ)
    (ρ : Matrix.GeneralLinearGroup (Fin d) ℂ →* Matrix (Fin n) (Fin n) ℂ)
    (hρ : IsHolomorphicRep ρ) :
    (matRep (restrictU ρ)).IsIrreducible ↔ (matRep ρ).IsIrreducible := by sorry

end BipartiteQS.SchurWeyl
