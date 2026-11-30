-- Prove2me | Theorems.hex_a9.hex_a4.Thm_GroundTheory_Global_algebraMap_mem_invDifferentAdeles_iff
-- name    : GroundTheory.Global.algebraMap_mem_invDifferentAdeles_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:17:25.16454+00:00
-- url     : https://prove2.me/theorems/a9a452d5-5beb-59bc-a08f-a84c79b123a1
-- title:
--   Global: algebra Map mem inv Different Adeles iff
-- statement:
--   The Global construction uses the algebra Map mem inv Different Adeles iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicChar.lean#L234-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicChar.lean#L234-L241

import Mathlib
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_45.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteTraceAlgebraMap
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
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
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform nonZeroDivisors
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}

theorem GroundTheory.Global.algebraMap_mem_invDifferentAdeles_iff (k : K) :
    algebraMap K 𝔸[K] k ∈ invDifferentAdeles K ↔
      k ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 K) K) := by sorry
