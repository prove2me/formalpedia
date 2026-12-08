-- Prove2me | Theorems.hex_77.hex_e0.Thm_NeutronDiffQ_observation_2
-- name    : NeutronDiffQ.observation_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:56.64379+00:00
-- url     : https://prove2.me/theorems/77e044c3-7d75-54de-a95e-1d2ef0cc554e
-- title:
--   Observation 2 — $I^d_{l\to L}$ is the product of one-level interpolation operators
-- statement:
--   For every dimension $d$ and levels $L>l\ge1$,
--   $$I^d_{l\to L}=I^d_{L-1\to L}\,I^d_{L-2\to L-1}\cdots I^d_{l\to l+1}.$$
--
--   Together with Lemmas 8 and 9 this bounds the norm of every multilevel interpolation operator.
--
--   Differences from the source:
--   - encoding: the product (78) for L > l → L = l + k with k ≥ 1 and the product written recursively (interpChain); reason: the same product of the same factors
--   - reading: any dimension d and levels L > l → 1 ≤ d and 1 ≤ l; reason: d is the dimension of the cube [0,1]^d; Definition 9 counts grid levels from l = 1 (N^(d)_L = Σ_{l=1}^L n^d_l, h = 2^{-l}); level 0 has no interior node
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Observation 2, p. 19

import Mathlib
import Definitions.hex_e9.hex_93.Def_NeutronDiffQ_Interp

open scoped Matrix

namespace NeutronDiffQ

/-- **Observation 2** (arXiv:2604.05098v2, p. 19; product of interpolation operators). For any
`L > l`, `I^d_{l→L} = I^d_{L−1→L} I^d_{L−2→L−1} ⋯ I^d_{l→l+1}` (78); here `L = l + k`, `k ≥ 1`. -/
theorem observation_2 (d l k : ℕ) (hd : 1 ≤ d) (hl : 1 ≤ l) (hk : 1 ≤ k) :
    interp d l (l + k) = interpChain d l k := by sorry

end NeutronDiffQ
