-- Prove2me | Theorems.hex_a2.hex_03.Thm_GroundTheory_Global_cosetIndicator_zero_eq
-- name    : GroundTheory.Global.cosetIndicator_zero_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:44:42.31429+00:00
-- url     : https://prove2.me/theorems/a203a1ba-2c80-5988-b7cd-c901ab003d39
-- title:
--   Global: coset Indicator zero eq
-- statement:
--   The Global construction uses the coset Indicator zero eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L82-L84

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

theorem GroundTheory.Global.cosetIndicator_zero_eq (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    cosetIndicator I 0 = (idealFiniteAdeles I : Set 𝔸ᶠ[K]).indicator 1 := by sorry
