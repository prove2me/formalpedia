-- Prove2me | Theorems.hex_63.hex_af.Thm_Eden_torus_recurrence_nhds
-- name    : Eden.torus_recurrence_nhds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:54:02.785723+00:00
-- url     : https://prove2.me/theorems/63af886a-b8c4-5cfe-9a2d-7fabc0fcd75f
-- title:
--   Eden: torus recurrence nhds
-- statement:
--   Every neighbourhood in T is revisited after any prescribed positive real time.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/TorusRecurrence.lean#L70-L75
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/TorusRecurrence.lean#L70-L75

import Definitions.hex_e2.hex_99.Def_Eden_TorusAngles
import Definitions.hex_67.hex_18.Def_Eden_DerivativeFrames
import Definitions.hex_62.hex_d6.Def_Eden_Uniqueness
import Mathlib.Topology.MetricSpace.Cauchy
import Definitions.hex_bf.hex_e4.Def_Eden_TorusRecurrence
set_option autoImplicit true
noncomputable section
open Set Filter Topology
open Eden

theorem Eden.torus_recurrence_nhds (c : ℝ) (p : torus) {U : Set torus}
    (hU : U ∈ 𝓝 p) {R : ℝ} (_hR : 0 < R) :
    ∃ t : ℝ, R < t ∧ torusEvolution c t p ∈ U := by sorry
