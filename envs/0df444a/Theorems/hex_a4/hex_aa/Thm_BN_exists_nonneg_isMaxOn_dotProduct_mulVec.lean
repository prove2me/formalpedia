-- Prove2me | Theorems.hex_a4.hex_aa.Thm_BN_exists_nonneg_isMaxOn_dotProduct_mulVec
-- name    : BN.exists_nonneg_isMaxOn_dotProduct_mulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:52:43.261379+00:00
-- url     : https://prove2.me/theorems/a4aaaeda-0edf-5eb5-9c1e-9959e7674bd4
-- title:
--   BN: exists nonneg is Max On dot Product mul Vec
-- statement:
--   **SP02.** If `B` is also entrywise nonnegative, some maximizer is nonnegative.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Perron.lean#L89-L97
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Perron.lean#L89-L97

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

theorem BN.exists_nonneg_isMaxOn_dotProduct_mulVec (hB : B.IsHermitian)
    (hnn : ∀ i j, 0 ≤ B i j) [Nonempty n] :
    ∃ u, u ∈ l2Sphere ∧ (∀ i, 0 ≤ u i) ∧
      IsMaxOn (fun x : n → ℝ => x ⬝ᵥ B *ᵥ x) l2Sphere u := by sorry
