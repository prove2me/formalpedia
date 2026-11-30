-- Prove2me | Theorems.hex_96.hex_48.Thm_GroundTheory_Global_measurableSet_idealFiniteAdeles
-- name    : GroundTheory.Global.measurableSet_idealFiniteAdeles
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:44:55.644655+00:00
-- url     : https://prove2.me/theorems/9648113f-404d-5e70-8e2d-7cede198756a
-- title:
--   Global: measurable Set ideal Finite Adeles
-- statement:
--   The Global construction uses the measurable Set ideal Finite Adeles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L24-L26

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

theorem GroundTheory.Global.measurableSet_idealFiniteAdeles (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    MeasurableSet (idealFiniteAdeles I : Set 𝔸ᶠ[K]) := by sorry
