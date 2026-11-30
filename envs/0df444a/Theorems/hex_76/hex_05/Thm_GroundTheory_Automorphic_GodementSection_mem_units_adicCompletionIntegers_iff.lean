-- Prove2me | Theorems.hex_76.hex_05.Thm_GroundTheory_Automorphic_GodementSection_mem_units_adicCompletionIntegers_iff
-- name    : GroundTheory.Automorphic.GodementSection.mem_units_adicCompletionIntegers_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:25:01.748863+00:00
-- url     : https://prove2.me/theorems/7605d010-3798-56bf-9c82-ae2fb35671ef
-- title:
--   Godement Section: mem units adic Completion Integers iff
-- statement:
--   The Godement Section construction uses the mem units adic Completion Integers iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L320-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L320-L334

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.GodementSection.mem_units_adicCompletionIntegers_iff {v : HeightOneSpectrum (𝓞 K)}
    (x : (v.adicCompletion K)ˣ) :
    x ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units ↔
      Valued.v (x : v.adicCompletion K) = 1 := by sorry
