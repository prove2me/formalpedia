-- Prove2me | Theorems.hex_8a.hex_01.Thm_GroundTheory_Global_finiteAdeleMeasure_idealFiniteAdeles_ne_top
-- name    : GroundTheory.Global.finiteAdeleMeasure_idealFiniteAdeles_ne_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:16.581817+00:00
-- url     : https://prove2.me/theorems/8a0190c2-b4bb-5942-9724-26eb2c9f117e
-- title:
--   Global: finite Adele Measure ideal Finite Adeles ne top
-- statement:
--   The Global construction uses the finite Adele Measure ideal Finite Adeles ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatDual.lean#L169-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatDual.lean#L169-L172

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

theorem GroundTheory.Global.finiteAdeleMeasure_idealFiniteAdeles_ne_top (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    finiteAdeleMeasure K (idealFiniteAdeles I) ≠ ∞ := by sorry
