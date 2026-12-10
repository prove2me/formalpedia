-- Prove2me | Theorems.hex_a3.hex_fa.Thm_NeutronDiffQ_lemma_31
-- name    : NeutronDiffQ.lemma_31
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:22.26948+00:00
-- url     : https://prove2.me/theorems/a3fa0284-4569-55e9-9dde-4bee46f5ae0b
-- title:
--   Lemma 31 — $\|\hat u-\hat v\|\le2\|u-v\|/\|u\|$
-- statement:
--   Let $u,v$ be nonzero vectors of a real normed space and $\hat u=u/\|u\|$, $\hat v=v/\|v\|$. Then
--   $$\|\hat u-\hat v\|\le\frac{2\|u-v\|}{\|u\|}.$$
--
--   This converts closeness of vectors into closeness of their normalizations in the proof of Lemma 30.
--
--   Differences from the source:
--   - generalization: vectors (ℓ² vectors and L² functions in the paper) → any real normed space; reason: the paper's uses are special cases
--   - encoding: u, v arbitrary → u ≠ 0 and v ≠ 0; reason: û and v̂ are defined only for nonzero vectors
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Lemma 31, p. 53

import Mathlib

namespace NeutronDiffQ

/-- **Lemma 31** (arXiv:2604.05098v2, p. 53). For nonzero vectors `u`, `v` of a real normed space,
with `û = u/‖u‖` and `v̂ = v/‖v‖`, `‖û − v̂‖ ≤ 2‖u − v‖/‖u‖` (E39). -/
theorem lemma_31 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) (hu : u ≠ 0)
    (hv : v ≠ 0) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ / ‖u‖ := by sorry

end NeutronDiffQ
