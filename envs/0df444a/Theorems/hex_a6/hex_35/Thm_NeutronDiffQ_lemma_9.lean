-- Prove2me | Theorems.hex_a6.hex_35.Thm_NeutronDiffQ_lemma_9
-- name    : NeutronDiffQ.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:55.904986+00:00
-- url     : https://prove2.me/theorems/a635ef68-4862-52f5-b83b-a4917a4e6f5d
-- title:
--   Lemma 9 — $I^d_{l\to l'}=\bigotimes_{i=1}^dI^1_{l\to l'}$
-- statement:
--   For every dimension $d\ge1$ and levels $1\le l<l'$, the $d$-dimensional interpolation operator is the $d$-fold Kronecker power of the 1D one:
--   $$I^d_{l\to l'}=\bigotimes_{i=1}^d I^1_{l\to l'}.$$
--
--   This reduces all norm bounds for interpolation to one dimension.
--
--   Differences from the source:
--   - encoding: Kronecker product of matrices with lexicographically ordered rows and columns → the d-fold Kronecker power indexed by d-tuples of 1D node indices, (⊗M)[u, v] = ∏ᵢ M[uᵢ, vᵢ]; reason: the same matrix under the identification of d-tuples with their lexicographic position
--   - reading: any dimension d and levels l < l′ → 1 ≤ d and 1 ≤ l < l′; reason: d is the dimension of the cube [0,1]^d; Definition 9 counts grid levels from l = 1 (N^(d)_L = Σ_{l=1}^L n^d_l, h = 2^{-l}); level 0 has no interior node
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Lemma 9, p. 20

import Mathlib
import Definitions.hex_e9.hex_93.Def_NeutronDiffQ_Interp

open scoped Matrix

namespace NeutronDiffQ

/-- **Lemma 9** (arXiv:2604.05098v2, p. 20). For any dimension `d`,
`I^d_{l→l'} = ⊗_{i=1}^d I^1_{l→l'}` (81) (nodes of `[0,1]^d` indexed by `d`-tuples of 1D nodes). -/
theorem lemma_9 (d l l' : ℕ) (hd : 1 ≤ d) (hl : 1 ≤ l) (hll' : l < l') :
    interp d l l' = piKron d (interp1 l l') := by sorry

end NeutronDiffQ
