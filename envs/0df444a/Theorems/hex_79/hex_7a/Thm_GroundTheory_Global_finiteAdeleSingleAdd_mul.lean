-- Prove2me | Theorems.hex_79.hex_7a.Thm_GroundTheory_Global_finiteAdeleSingleAdd_mul
-- name    : GroundTheory.Global.finiteAdeleSingleAdd_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:44:50.997788+00:00
-- url     : https://prove2.me/theorems/797acf2e-a10c-520b-a8a7-ed7bf5840e22
-- title:
--   Global: finite Adele Single Add mul
-- statement:
--   The Global construction uses the finite Adele Single Add mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatDual.lean#L102-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatDual.lean#L102-L108

import Mathlib
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_eb.hex_e4.Def_GroundTheory_GlobalFields_TateThesis_TraceDualLattice
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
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
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.finiteAdeleSingleAdd_mul (v : HeightOneSpectrum (𝓞 K)) (w : v.adicCompletion K)
    (y : 𝔸ᶠ[K]) : finiteAdeleSingleAdd v w * y = finiteAdeleSingleAdd v (w * y v) := by sorry
