-- Prove2me | Theorems.hex_50.hex_4a.Thm_GroundTheory_Global_integral_indicator_mul_finiteAdelicChar
-- name    : GroundTheory.Global.integral_indicator_mul_finiteAdelicChar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:53:06.983242+00:00
-- url     : https://prove2.me/theorems/504a3ea8-d19b-57e1-94b1-bda1cf8703c1
-- title:
--   Global: integral indicator mul finite Adelic Char
-- statement:
--   The Global construction uses the integral indicator mul finite Adelic Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L218-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L218-L262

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

theorem GroundTheory.Global.integral_indicator_mul_finiteAdelicChar (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (w : 𝔸ᶠ[K]) :
    ∫ x, (idealFiniteAdeles I : Set 𝔸ᶠ[K]).indicator (1 : 𝔸ᶠ[K] → ℂ) x *
        (finiteAdelicChar K (x * w) : ℂ) ∂finiteAdeleMeasure K =
      ((finiteAdeleMeasure K (idealFiniteAdeles I)).toReal : ℂ) *
        (idealFiniteAdeles (traceDualIdeal K I) : Set 𝔸ᶠ[K]).indicator 1 w := by sorry
