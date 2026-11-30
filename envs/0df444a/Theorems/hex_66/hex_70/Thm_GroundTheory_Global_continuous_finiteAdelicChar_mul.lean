-- Prove2me | Theorems.hex_66.hex_70.Thm_GroundTheory_Global_continuous_finiteAdelicChar_mul
-- name    : GroundTheory.Global.continuous_finiteAdelicChar_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:44:50.997961+00:00
-- url     : https://prove2.me/theorems/6670f244-9d5a-53ba-829b-edb9f84c33f5
-- title:
--   Global: continuous finite Adelic Char mul
-- statement:
--   The Global construction uses the continuous finite Adelic Char mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L191-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L191-L193

import Mathlib
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
  Topology Filter
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.continuous_finiteAdelicChar_mul (y : 𝔸ᶠ[K]) :
    Continuous fun x : 𝔸ᶠ[K] ↦ (finiteAdelicChar K (x * y) : ℂ) := by sorry
