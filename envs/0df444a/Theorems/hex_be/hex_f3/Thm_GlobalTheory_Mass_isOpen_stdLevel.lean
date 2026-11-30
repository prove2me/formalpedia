-- Prove2me | Theorems.hex_be.hex_f3.Thm_GlobalTheory_Mass_isOpen_stdLevel
-- name    : GlobalTheory.Mass.isOpen_stdLevel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:09:31.35517+00:00
-- url     : https://prove2.me/theorems/bef3fa13-7e37-590c-86ef-ed59525c35c1
-- title:
--   Mass: is Open std Level
-- statement:
--   The Mass construction uses the is Open std Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassEqSumOfBijective.lean#L392-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassEqSumOfBijective.lean#L392-L402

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

theorem GlobalTheory.Mass.isOpen_stdLevel : IsOpen (stdLevel σ J : Set (HA (Af F) σ J)) := by sorry
