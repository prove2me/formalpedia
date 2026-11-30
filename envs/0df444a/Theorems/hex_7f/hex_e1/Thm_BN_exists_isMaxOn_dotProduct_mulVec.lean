-- Prove2me | Theorems.hex_7f.hex_e1.Thm_BN_exists_isMaxOn_dotProduct_mulVec
-- name    : BN.exists_isMaxOn_dotProduct_mulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:38.338954+00:00
-- url     : https://prove2.me/theorems/7fe176a2-61d7-414d-849c-b253f3082321
-- title:
--   BN: exists is Max On dot Product mul Vec
-- statement:
--   **SP02** (existence). The Rayleigh form of a symmetric matrix attains a maximum on
--   the Euclidean unit sphere.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Perron.lean#L83-L86
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Perron.lean#L83-L86

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
set_option autoImplicit true
open BN
open Matrix Module.End Metric WithLp
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}

theorem BN.exists_isMaxOn_dotProduct_mulVec (_hB : B.IsHermitian) [Nonempty n] :
    ∃ u, u ∈ l2Sphere ∧ IsMaxOn (fun x : n → ℝ => x ⬝ᵥ B *ᵥ x) l2Sphere u := by sorry
