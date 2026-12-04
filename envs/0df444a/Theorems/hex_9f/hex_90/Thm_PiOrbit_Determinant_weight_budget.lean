-- Prove2me | Theorems.hex_9f.hex_90.Thm_PiOrbit_Determinant_weight_budget
-- name    : PiOrbit.Determinant.weight_budget
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:15:03.931765+00:00
-- url     : https://prove2.me/theorems/9f9047cf-8dae-52f1-8054-9f1d564da965
-- title:
--   Weight budget for distinct determinant labels
-- statement:
--   Let each row choose a distinct label and suppose each label outside an exceptional set of size $s$ has cost at least $A$. With $M$ rows and offsets $r_i$, the sum of the nonnegative cost differences is at least $((M-s)A-\sum_i r_i)_+$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchDeterminant.lean#L29-L56

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open Finset Matrix

theorem PiOrbit.Determinant.weight_budget {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (cost : J → ℕ) (offset : I → ℕ) (A : ℕ) (bad : Finset J)
    (hbad : ∀ j ∉ bad, A ≤ cost j) (f : I → J) (hf : Function.Injective f) :
    (Fintype.card I - bad.card) * A - ∑ i, offset i ≤
      ∑ i, (cost (f i) - offset i) := by sorry
