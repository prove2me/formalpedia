-- Prove2me | Theorems.hex_d3.hex_82.Thm_GroundTheory_Global_finiteAdelicChar_mul_indicator_mem
-- name    : GroundTheory.Global.finiteAdelicChar_mul_indicator_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:44:54.828504+00:00
-- url     : https://prove2.me/theorems/d3820fc9-c045-5939-bb49-df590fb781e2
-- title:
--   Global: finite Adelic Char mul indicator mem
-- statement:
--   The Global construction uses the finite Adelic Char mul indicator mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L293-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L293-L298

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

theorem GroundTheory.Global.finiteAdelicChar_mul_indicator_mem (a : 𝔸ᶠ[K]) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (fun y ↦ (finiteAdelicChar K (a * y) : ℂ) *
      (idealFiniteAdeles J : Set 𝔸ᶠ[K]).indicator 1 y) ∈ finiteSchwartzBruhat K := by sorry
