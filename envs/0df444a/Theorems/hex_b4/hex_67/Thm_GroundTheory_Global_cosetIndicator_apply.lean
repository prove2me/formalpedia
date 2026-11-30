-- Prove2me | Theorems.hex_b4.hex_67.Thm_GroundTheory_Global_cosetIndicator_apply
-- name    : GroundTheory.Global.cosetIndicator_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T10:08:18.503025+00:00
-- url     : https://prove2.me/theorems/b4670a75-240c-4248-ae09-74edac9f48c9
-- title:
--   Global: coset Indicator apply
-- statement:
--   The Global construction uses the coset Indicator apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L77-L80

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
open Classical

theorem GroundTheory.Global.cosetIndicator_apply (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a x : 𝔸ᶠ[K]) :
    cosetIndicator I a x = if x - a ∈ idealFiniteAdeles I then 1 else 0 := by sorry
