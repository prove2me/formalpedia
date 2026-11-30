-- Prove2me | Theorems.hex_ad.hex_36.Thm_GroundTheory_Global_finiteFourier_finiteAdelicChar_mul_indicator
-- name    : GroundTheory.Global.finiteFourier_finiteAdelicChar_mul_indicator
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:44:57.028029+00:00
-- url     : https://prove2.me/theorems/ad362031-d3f1-5e00-a98c-08c4fe688ac2
-- title:
--   Global: finite Fourier finite Adelic Char mul indicator
-- statement:
--   The Global construction uses the finite Fourier finite Adelic Char mul indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L300-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L300-L311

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

theorem GroundTheory.Global.finiteFourier_finiteAdelicChar_mul_indicator (a : 𝔸ᶠ[K])
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (z : 𝔸ᶠ[K]) :
    finiteFourier K (fun y ↦ (finiteAdelicChar K (a * y) : ℂ) *
        (idealFiniteAdeles J : Set 𝔸ᶠ[K]).indicator 1 y) z =
      ((finiteAdeleMeasure K (idealFiniteAdeles J)).toReal : ℂ) *
        (idealFiniteAdeles (traceDualIdeal K J) : Set 𝔸ᶠ[K]).indicator 1 (a + z) := by sorry
