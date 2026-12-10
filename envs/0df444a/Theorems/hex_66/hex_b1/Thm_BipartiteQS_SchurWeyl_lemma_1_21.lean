-- Prove2me | Theorems.hex_66.hex_b1.Thm_BipartiteQS_SchurWeyl_lemma_1_21
-- name    : BipartiteQS.SchurWeyl.lemma_1_21
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:03:52.40849+00:00
-- url     : https://prove2.me/theorems/66b172c3-130d-5a26-8db1-ddc11d2adc06
-- title:
--   Lemma 1.21 — $e_T|v\rangle=0$ when the frequency vector of $|v\rangle$ is not majorised by $\lambda$
-- statement:
--   Let $|v\rangle$ be a basis vector of $(\mathbb C^d)^{\otimes k}$ with frequency distribution $f$, where $f_j$ is the number of tensor positions carrying the letter $j$. Then $e_T|v\rangle=0$ (that is, $V(e_T)|v\rangle=0$) for every standard Young tableau $T$ with frame $\lambda\vdash k$ and $f\not\prec\lambda$. Here $f\prec\lambda$ compares the decreasingly sorted $f$ with $\lambda$: every partial sum of the $l$ largest entries of $f$ is at most $\lambda_1+\cdots+\lambda_l$, and the totals agree.
--
--   Differences from the source:
--   - encoding: basis vector |v⟩ and its frequency vector; f ≺ λ for vectors of different length → basis vector of a word w : Fin k → Fin d; Majorized (freq w) λ with zero padding and sums of the l largest entries; reason: same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Lemma 1.21, p. 24

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra
import Definitions.hex_63.hex_78.Def_BipartiteQS_SchurWeyl_TensorActions
import Definitions.hex_61.hex_97.Def_BipartiteQS_SchurWeyl_Young

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl

open Matrix
open scoped Kronecker

/-- **Lemma 1.21** (Christandl, arXiv:quant-ph/0604183v1, p. 24). Let `|v⟩` be the basis vector of
the word `w` in `(ℂ^d)^{⊗k}`, with frequency distribution `f` (`f_j` = number of positions carrying
the letter `j`). Then `e_T |v⟩ = 0` for all standard Young tableaux `T` with frame `λ ⊢ k` and
`f ⊀ λ` (the sorted frequency vector is not majorised by `λ`). -/
theorem lemma_1_21 (d k : ℕ) (w : Word d k) (fr : Frame k k) (T : StdTableau fr)
    (h : ¬ Majorized (freq w) fr.1) :
    permAlg d k (youngSym T.1) *ᵥ basisVec w = 0 := by sorry

end BipartiteQS.SchurWeyl
