-- Prove2me | Theorems.hex_bc.hex_26.Thm_GroundTheory_Global_HeckeCharacter_localEpsilon_half_of_dvd
-- name    : GroundTheory.Global.HeckeCharacter.localEpsilon_half_of_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:52:56.479268+00:00
-- url     : https://prove2.me/theorems/bc268c04-53af-5bc8-a786-9e0407dadc27
-- title:
--   Hecke Character: local Epsilon half of dvd
-- statement:
--   The Hecke Character construction uses the local Epsilon half of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RootNumberLocalPlace.lean#L178-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RootNumberLocalPlace.lean#L178-L268

import Mathlib
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Definitions.hex_1c.hex_02.Def_GroundTheory_AutomorphicForms_GL2_FiniteAdeleDecomp
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_c7.hex_a7.Thm_GroundTheory_Automorphic_GodementSection_continuous_localChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar


set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory WithZero
  GroundTheory.LocalField IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar continuous_localChar)
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))

theorem GroundTheory.Global.HeckeCharacter.localEpsilon_half_of_dvd (hv : v.asIdeal ∣ χ.conductor) (a : (v.adicCompletion K)ˣ)
    (ha : ord (a : v.adicCompletion K) = χ.condExp v + differentExp v) :
    localEpsilon (localChar χ v) (localAdelicChar K v) (1 / 2) =
      (Real.sqrt ((Ideal.absNorm v.asIdeal ^ multiplicity v.asIdeal χ.conductor : ℕ) : ℝ) : ℂ) *
        (χ.localComponent v a : ℂ) *
        ∫ y, χ.finiteTest v y * (localAdelicChar K v ((a : v.adicCompletion K)⁻¹ * y) : ℂ)
          ∂haarIntegers (v.adicCompletion K) := by sorry
