-- Prove2me | Theorems.hex_a0.hex_b6.Thm_GroundTheory_Global_finiteAdeleMeasure_idealFiniteAdeles_mul_traceDual
-- name    : GroundTheory.Global.finiteAdeleMeasure_idealFiniteAdeles_mul_traceDual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:44:51.052835+00:00
-- url     : https://prove2.me/theorems/a0b6e4f9-f480-5dee-a637-d8b2bfd182b8
-- title:
--   Global: finite Adele Measure ideal Finite Adeles mul trace Dual
-- statement:
--   The Global construction uses the finite Adele Measure ideal Finite Adeles mul trace Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatDual.lean#L174-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatDual.lean#L174-L190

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

theorem GroundTheory.Global.finiteAdeleMeasure_idealFiniteAdeles_mul_traceDual (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (finiteAdeleMeasure K (idealFiniteAdeles I)).toReal *
      (finiteAdeleMeasure K (idealFiniteAdeles (traceDualIdeal K I))).toReal = 1 := by sorry
