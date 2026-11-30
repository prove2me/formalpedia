-- Prove2me | Theorems.hex_d4.hex_de.Thm_GroundTheory_Global_count_traceDualIdeal
-- name    : GroundTheory.Global.count_traceDualIdeal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:53:12.399242+00:00
-- url     : https://prove2.me/theorems/d4de0035-09e2-4745-9717-4477aa9ba4b9
-- title:
--   Global: count trace Dual Ideal
-- statement:
--   The Global construction uses the count trace Dual Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatDual.lean#L110-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatDual.lean#L110-L116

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

theorem GroundTheory.Global.count_traceDualIdeal (v : HeightOneSpectrum (𝓞 K)) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    FractionalIdeal.count K v (traceDualIdeal K I : FractionalIdeal (𝓞 K)⁰ K) =
      -(FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) +
        FractionalIdeal.count K v ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) :
          FractionalIdeal (𝓞 K)⁰ K)) := by sorry
