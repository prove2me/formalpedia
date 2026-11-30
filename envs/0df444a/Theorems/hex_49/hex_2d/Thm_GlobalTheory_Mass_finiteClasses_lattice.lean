-- Prove2me | Theorems.hex_49.hex_2d.Thm_GlobalTheory_Mass_finiteClasses_lattice
-- name    : GlobalTheory.Mass.finiteClasses_lattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:41:25.807629+00:00
-- url     : https://prove2.me/theorems/492dad9c-6d58-5fe7-8905-5e680516674c
-- title:
--   Mass: finite Classes lattice
-- statement:
--   The Mass construction uses the finite Classes lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassEqSumOfBijective.lean#L430-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassEqSumOfBijective.lean#L430-L441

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
variable {σ J}

theorem GlobalTheory.Mass.finiteClasses_lattice (hσ : IsCMExt F E σ) (hJ : IsHermND σ J) (hd : IsTotDef σ J)
    (Λ : Submodule (𝓞 E) (Fin M → E)) (hΛ : Module.Finite (𝓞 E) Λ)
    (hsp : Submodule.span E (Λ : Set (Fin M → E)) = ⊤) :
    FiniteClasses (ratIn (Af F) σ J) (((levelAfL σ J Λ).subgroupOf (UPts σ J (Af F))).comap
      (swapPts (Af F) σ J : HA (Af F) σ J →* UPts σ J (Af F))) := by sorry
