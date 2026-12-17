-- Prove2me | Theorems.hex_c0.hex_17.Thm_NeutronDiffQ_theorem_7
-- name    : NeutronDiffQ.theorem_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:17.768479+00:00
-- url     : https://prove2.me/theorems/c0176042-33b6-553e-b9f8-5eb37ee4e1fc
-- title:
--   Theorem 7 — $\|F^d_L\|=O((1/h)^{d/2})$ for the modified BPX preconditioner
-- statement:
--   For every dimension $d\ge1$, the spectral norm of the modified BPX preconditioner $F^d_L=\sum_{l=1}^L2^{-l(2-d)/2}I^{d''}_{l\to L}$ (Definition 12) satisfies, as $L\to\infty$,
--   $$\|F^d_L\|=O\big((1/h)^{d/2}\big),\qquad h=2^{-L},$$
--   with a constant that may depend on $d$.
--
--   This bounds the subnormalization of the block encoding of the preconditioner.
--
--   Differences from the source:
--   - reading: the dimension d is left implicit → 1 ≤ d; reason: d is the dimension of the cube [0,1]^d
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Theorem 7, p. 22

import Mathlib
import Definitions.hex_e9.hex_93.Def_NeutronDiffQ_Interp

open scoped Matrix

namespace NeutronDiffQ

/-- **Theorem 7** (arXiv:2604.05098v2, p. 22). The spectral norm of the modified BPX
preconditioner satisfies `‖F^d_L‖ = O((1/h)^{d/2})` as `L → ∞`, where `h = 2^{−L}`; the constant
may depend on `d`. -/
theorem theorem_7 (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      specNorm (bpx d L) ≤ C * (1 / (1 / (2 : ℝ) ^ L)) ^ ((d : ℝ) / 2) := by sorry

end NeutronDiffQ
