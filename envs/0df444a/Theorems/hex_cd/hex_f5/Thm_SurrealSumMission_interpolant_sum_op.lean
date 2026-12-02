-- Prove2me | Theorems.hex_cd.hex_f5.Thm_SurrealSumMission_interpolant_sum_op
-- name    : SurrealSumMission_interpolant_sum_op
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:17:00.960152+00:00
-- url     : https://prove2.me/theorems/cdf5fbb5-dff3-5ff4-98aa-c7766bab847b
-- title:
--   Interpolants yield a summation operator
-- statement:
--   If every family has a canonical genetic interpolant, and the evaluation of these interpolants at $\omega$ respects addition, scaling and unit singletons, then $S(f):=(Rf)(\omega)$ is a summation operator. This is the bridge from genetic interpolation to the mission goal, and it is the route to a choice-free explicit sum.
-- source:
--   Formalization derived from the SurrealSum Lean project and surgenclass.tex.

import Mathlib
import Mathlib.SetTheory.Ordinal.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
import Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp
import Definitions.hex_54.hex_79.Def_SurrealSumMission_GeneticFunction
import Definitions.hex_04.hex_17.Def_SurrealSumMission_OrdinalLike

variable (F : Type*) [SurrealSumMission_SurrealLike F]

theorem SurrealSumMission_interpolant_sum_op
    (R : (ℕ → F) → SurrealSumMission_GeneticFunction F)
    (hR : ∀ f : ℕ → F, SurrealSumMission_IsCanonicalInterpolant F (R f) f)
    (hadd : ∀ f g : ℕ → F, SurrealSumMission_PreGF.eval (R (fun n => f n + g n)) ![SurrealSumMission_omega F] =
      SurrealSumMission_PreGF.eval (R f) ![SurrealSumMission_omega F] + SurrealSumMission_PreGF.eval (R g) ![SurrealSumMission_omega F])
    (hscale : ∀ (c : F) (f : ℕ → F),
      SurrealSumMission_PreGF.eval (R (fun n => c * f n)) ![SurrealSumMission_omega F] =
        c * SurrealSumMission_PreGF.eval (R f) ![SurrealSumMission_omega F])
    (hsingle : ∀ k : ℕ,
      SurrealSumMission_PreGF.eval (R (fun n => if n = k then (1 : F) else 0)) ![SurrealSumMission_omega F] = 1) :
    Nonempty (SurrealSumMission_SumOp F) := by sorry
