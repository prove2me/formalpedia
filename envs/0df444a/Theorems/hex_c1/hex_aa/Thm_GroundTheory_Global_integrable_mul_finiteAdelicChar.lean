-- Prove2me | Theorems.hex_c1.hex_aa.Thm_GroundTheory_Global_integrable_mul_finiteAdelicChar
-- name    : GroundTheory.Global.integrable_mul_finiteAdelicChar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:44:44.260896+00:00
-- url     : https://prove2.me/theorems/c1aadbd8-3c60-5ef4-baa3-21bf7c7e5c7f
-- title:
--   Global: integrable mul finite Adelic Char
-- statement:
--   The Global construction uses the integrable mul finite Adelic Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L195-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L195-L199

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

theorem GroundTheory.Global.integrable_mul_finiteAdelicChar {f : 𝔸ᶠ[K] → ℂ} (hf : Integrable f (finiteAdeleMeasure K))
    (y : 𝔸ᶠ[K]) :
    Integrable (fun x ↦ f x * (finiteAdelicChar K (x * y) : ℂ)) (finiteAdeleMeasure K) := by sorry
