-- Prove2me | Theorems.hex_71.hex_5d.Thm_GroundTheory_Global_forall_finiteAdelicChar_mul_eq_one_iff
-- name    : GroundTheory.Global.forall_finiteAdelicChar_mul_eq_one_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T09:45:08.08809+00:00
-- url     : https://prove2.me/theorems/715d5b77-4ed2-4959-95d3-6d2600df6ada
-- title:
--   Global: forall finite Adelic Char mul eq one iff
-- statement:
--   The Global construction uses the forall finite Adelic Char mul eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatDual.lean#L118-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatDual.lean#L118-L155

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

theorem GroundTheory.Global.forall_finiteAdelicChar_mul_eq_one_iff (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (y : 𝔸ᶠ[K]) :
    (∀ x ∈ idealFiniteAdeles I, finiteAdelicChar K (x * y) = 1) ↔
      y ∈ idealFiniteAdeles (traceDualIdeal K I) := by sorry
