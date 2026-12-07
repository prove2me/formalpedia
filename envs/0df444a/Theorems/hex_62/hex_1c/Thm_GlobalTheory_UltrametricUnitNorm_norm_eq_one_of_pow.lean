-- Prove2me | Theorems.hex_62.hex_1c.Thm_GlobalTheory_UltrametricUnitNorm_norm_eq_one_of_pow
-- name    : GlobalTheory.UltrametricUnitNorm.norm_eq_one_of_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:16:13.007974+00:00
-- url     : https://prove2.me/theorems/621cbb04-ecff-5c21-85d3-3c03c74e1e72
-- title:
--   Ultrametric Unit Norm: norm eq one of pow
-- statement:
--   The Ultrametric Unit Norm construction uses the norm eq one of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootEqOfNormSubLtOne.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootEqOfNormSubLtOne.lean#L33-L35

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_87.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormSubLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UltrametricUnitNorm
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]

theorem GlobalTheory.UltrametricUnitNorm.norm_eq_one_of_pow {x : K} {m : ℕ} (hm : 0 < m) (hx : x ^ m = 1) : ‖x‖ = 1 := by sorry
