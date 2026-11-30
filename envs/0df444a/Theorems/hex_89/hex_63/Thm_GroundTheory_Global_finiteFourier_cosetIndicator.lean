-- Prove2me | Theorems.hex_89.hex_63.Thm_GroundTheory_Global_finiteFourier_cosetIndicator
-- name    : GroundTheory.Global.finiteFourier_cosetIndicator
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T10:08:19.980746+00:00
-- url     : https://prove2.me/theorems/8963c36c-d690-4a1d-a050-68ff05e41bb8
-- title:
--   Global: finite Fourier coset Indicator
-- statement:
--   The Global construction uses the finite Fourier coset Indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L264-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L264-L281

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

theorem GroundTheory.Global.finiteFourier_cosetIndicator (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a y : 𝔸ᶠ[K]) :
    finiteFourier K (cosetIndicator I a) y =
      ((finiteAdeleMeasure K (idealFiniteAdeles I)).toReal : ℂ) *
        ((finiteAdelicChar K (a * y) : ℂ) *
          (idealFiniteAdeles (traceDualIdeal K I) : Set 𝔸ᶠ[K]).indicator 1 y) := by sorry
