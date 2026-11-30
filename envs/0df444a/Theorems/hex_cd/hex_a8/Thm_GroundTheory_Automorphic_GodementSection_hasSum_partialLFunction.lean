-- Prove2me | Theorems.hex_cd.hex_a8.Thm_GroundTheory_Automorphic_GodementSection_hasSum_partialLFunction
-- name    : GroundTheory.Automorphic.GodementSection.hasSum_partialLFunction
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:46:13.068476+00:00
-- url     : https://prove2.me/theorems/cda8ed3d-d996-47b0-9a05-073e3a604c00
-- title:
--   Godement Section: has Sum partial LFunction
-- statement:
--   The Godement Section construction uses the has Sum partial LFunction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L304-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L304-L313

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

theorem GroundTheory.Automorphic.GodementSection.hasSum_partialLFunction (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun I : Ideal (𝓞 K) ↦ (if ∀ v ∈ S, ¬ v.asIdeal ∣ I then χ.coeff I else 0) *
      (Ideal.absNorm I : ℂ) ^ (-z)) (partialLFunction χ S z) := by sorry
