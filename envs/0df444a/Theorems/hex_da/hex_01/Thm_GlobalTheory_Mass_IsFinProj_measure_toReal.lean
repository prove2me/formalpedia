-- Prove2me | Theorems.hex_da.hex_01.Thm_GlobalTheory_Mass_IsFinProj_measure_toReal
-- name    : GlobalTheory.Mass.IsFinProj.measure_toReal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:09:21.313146+00:00
-- url     : https://prove2.me/theorems/da018d79-a542-5819-a2bb-48582df5e04c
-- title:
--   Is Fin Proj: measure to Real
-- statement:
--   The Is Fin Proj construction uses the measure to Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassEqSumOfBijective.lean#L544-L556
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassEqSumOfBijective.lean#L544-L556

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
variable {σ J} {π : HA (AF F) σ J →* HA (Af F) σ J}

theorem GlobalTheory.Mass.IsFinProj.measure_toReal (h : IsFinProj σ J π) (hσ : IsCMExt F E σ) (hJ : IsHermND σ J)
    (hd : IsTotDef σ J) {K : Subgroup (HA (Af F) σ J)} (hc : IsCompact (K : Set (HA (Af F) σ J)))
    (ho : IsOpen (K : Set (HA (Af F) σ J))) (μ : Measure (HA (AF F) σ J)) [μ.IsMulLeftInvariant]
    (hK1 : μ (K.comap π) = 1) {𝓕 : Set (HA (AF F) σ J)} (h𝓕 : IsFundamentalDomain (HFinIn (AF F) σ J) 𝓕 μ) :
    (μ 𝓕).toReal = unitaryMass σ J K := by sorry
