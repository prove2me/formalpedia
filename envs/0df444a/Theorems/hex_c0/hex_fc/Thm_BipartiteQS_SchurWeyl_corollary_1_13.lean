-- Prove2me | Theorems.hex_c0.hex_fc.Thm_BipartiteQS_SchurWeyl_corollary_1_13
-- name    : BipartiteQS.SchurWeyl.corollary_1_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:04:07.827481+00:00
-- url     : https://prove2.me/theorems/c0fca62f-2482-5712-aa10-d6845802b30e
-- title:
--   Corollary 1.13 — $e_Te_{T'}=0$ when $F(T)>F(T')$ lexicographically, and $e_T^2=n_Te_T$
-- statement:
--   Let $\lambda,\mu\vdash k$. If $\lambda>\mu$ in lexicographic order (the first nonzero difference $\lambda_i-\mu_i$ is positive), then $e_Te_{T'}=0$ for all standard tableaux $T$, $T'$ with $F(T)=\lambda$ and $F(T')=\mu$. Furthermore, $(e_T)^2=n_Te_T$ for some $n_T\in\mathbb C$, for every standard tableau $T$.
--
--   Differences from the source:
--   - encoding: frames λ, µ ⊢ k and the lexicographic order → frames as nonincreasing k-tuples with sum k, compared by LexLT on their integer vectors; reason: zero padding does not change the first nonzero difference
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Corollary 1.13, p. 12

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra
import Definitions.hex_63.hex_78.Def_BipartiteQS_SchurWeyl_TensorActions
import Definitions.hex_61.hex_97.Def_BipartiteQS_SchurWeyl_Young

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl

open Matrix
open scoped Kronecker

/-- **Corollary 1.13** (Christandl, arXiv:quant-ph/0604183v1, p. 12). If `λ > µ` in lexicographic
order (the first nonzero difference `λ_i − µ_i` is positive), then `e_T e_{T'} = 0` for all
standard tableaux `T`, `T'` with `F(T) = λ` and `F(T') = µ` (frames `λ, µ ⊢ k`). Furthermore
`(e_T)² = n_T e_T` for some `n_T ∈ ℂ`. -/
theorem corollary_1_13 (k : ℕ) :
    (∀ fr fr' : Frame k k, LexLT fr'.toInt fr.toInt →
      ∀ (T : StdTableau fr) (T' : StdTableau fr'), youngSym T.1 * youngSym T'.1 = 0) ∧
    (∀ (fr : Frame k k) (T : StdTableau fr),
      ∃ n : ℂ, youngSym T.1 * youngSym T.1 = n • youngSym T.1) := by sorry

end BipartiteQS.SchurWeyl
