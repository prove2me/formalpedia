-- Prove2me | Theorems.hex_d9.hex_85.Thm_O3_Stage8EuclideanMinimizer_euclideanPsi_strongLower_at_minimizer
-- name    : O3.Stage8EuclideanMinimizer.euclideanPsi_strongLower_at_minimizer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:15:37.791526+00:00
-- url     : https://prove2.me/theorems/d9853887-0916-552d-9e8d-59b939a52c55
-- title:
--   Stage8 Euclidean Minimizer: euclidean Psi strong Lower at minimizer
-- statement:
--   Exact `M`-strong lower bound at the explicit minimizer.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanMinimizer.lean#L103-L109
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanMinimizer.lean#L103-L109

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_85.hex_a1.Def_O3_Stage8EuclideanMinimizer
set_option autoImplicit true
open O3
open O3.Stage8EuclideanMinimizer

theorem O3.Stage8EuclideanMinimizer.euclideanPsi_strongLower_at_minimizer {M : ℝ} (hM : 0 < M) {d : ℕ}
    (x₀ s : Point d) (c : ℝ) (x : Point d) :
    euclideanPsi M x₀ s c x ≥
      euclideanPsi M x₀ s c (euclideanPsiMinimizer M x₀ s) +
        M / 2 *
          (lpNorm 2 (x - euclideanPsiMinimizer M x₀ s)) ^ (2 : ℕ) := by sorry
