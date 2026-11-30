-- Prove2me | Theorems.hex_5d.hex_aa.Thm_GroundTheory_Global_exists_sub_mem_invDifferentAdeles
-- name    : GroundTheory.Global.exists_sub_mem_invDifferentAdeles
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:12.644301+00:00
-- url     : https://prove2.me/theorems/5daa17f0-454e-51c8-b889-3f5be72a5d32
-- title:
--   Global: exists sub mem inv Different Adeles
-- statement:
--   The Global construction uses the exists sub mem inv Different Adeles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicChar.lean#L229-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicChar.lean#L229-L232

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

theorem GroundTheory.Global.exists_sub_mem_invDifferentAdeles (x : 𝔸[K]) :
    ∃ k : K, x - algebraMap K 𝔸[K] k ∈ invDifferentAdeles K := by sorry
