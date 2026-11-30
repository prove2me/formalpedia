-- Prove2me | Theorems.hex_8f.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_indicator_mul_awayFactor_eq
-- name    : GroundTheory.Automorphic.GodementSection.indicator_mul_awayFactor_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:21:36.339433+00:00
-- url     : https://prove2.me/theorems/8f7c030b-287d-5026-a3a2-05ade35bc5e3
-- title:
--   Godement Section: indicator mul away Factor eq
-- statement:
--   The Godement Section construction uses the indicator mul away Factor eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L378-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L378-L439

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

theorem GroundTheory.Automorphic.GodementSection.indicator_mul_awayFactor_eq (μ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v, v.asIdeal ∣ μ.conductor → v ∈ S) (z : ℂ) (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (if ∀ v ∈ S, finiteComponent v b ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units
      then (1 : ℂ) else 0) * awayFactor μ S z b =
      awayOrderTerm μ S z (ordFinsupp K (ofFinite b)) := by sorry
