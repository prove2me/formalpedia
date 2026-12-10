-- Prove2me | Theorems.hex_5a.hex_bb.Thm_BipartiteQS_SchurWeyl_corollary_1_23
-- name    : BipartiteQS.SchurWeyl.corollary_1_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:03:52.246698+00:00
-- url     : https://prove2.me/theorems/5abb57d2-eb51-58d0-bf31-57c7099e5aaf
-- title:
--   Corollary 1.23 — $U_\lambda$ occurs in $(\mathbb C^d)^{\otimes k}$ iff $\lambda\vdash(k,d)$
-- statement:
--   Let $\lambda\vdash k$ and let $T$ be a standard tableau of frame $\lambda$. The irreducible representation $U_\lambda\cong V(e_T)\mathcal H$ of $U(d)$ is contained in the tensor product representation on $\mathcal H=(\mathbb C^d)^{\otimes k}$, i.e. $V(e_T)\neq0$ on $\mathcal H$, if and only if $\lambda$ has no more than $d$ rows, i.e. $\lambda\vdash(k,d)$.
--
--   Differences from the source:
--   - reading: “U_λ is contained in the tensor product representation on H” → V(e_T) ≠ 0 on (ℂ^d)^{⊗k} for a standard tableau T of frame λ; reason: U_λ is realised as e_T H (p. 10 and §1.4.2, p. 25), and the proof shows exactly e_T H = 0 or e_T|v_T⟩ ≠ 0
--   - encoding: λ ⊢ k with at most d rows → λ as a nonincreasing k-tuple with λ_i = 0 for i ≥ d (0-based); reason: zero padding; same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Corollary 1.23, p. 25

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra
import Definitions.hex_63.hex_78.Def_BipartiteQS_SchurWeyl_TensorActions
import Definitions.hex_61.hex_97.Def_BipartiteQS_SchurWeyl_Young

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl

open Matrix
open scoped Kronecker

/-- **Corollary 1.23** (Christandl, arXiv:quant-ph/0604183v1, p. 25). The irreducible
representation `U_λ ≅ V(e_T) H` of `U(d)` (`T` a standard tableau of frame `λ ⊢ k`) is contained
in the tensor product representation on `H = (ℂ^d)^{⊗k}` — i.e. `V(e_T) H ≠ 0` — if and only if
`λ` has no more than `d` rows, i.e. `λ ⊢ (k, d)`. -/
theorem corollary_1_23 (d k : ℕ) (fr : Frame k k) (T : StdTableau fr) :
    permAlg d k (youngSym T.1) ≠ 0 ↔ AtMostRows fr d := by sorry

end BipartiteQS.SchurWeyl
