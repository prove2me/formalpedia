-- Prove2me | Theorems.hex_a0.hex_b9.Thm_GlobalTheory_AdelicU_mem_latHat_iff
-- name    : GlobalTheory.AdelicU.mem_latHat_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:23:11.207299+00:00
-- url     : https://prove2.me/theorems/a0b9313f-7db7-5111-a913-54a755884d93
-- title:
--   Adelic U: mem lat Hat iff
-- statement:
--   The Adelic U construction uses the mem lat Hat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L142-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L142-L190

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Theorems.hex_24.hex_e7.Thm_GlobalTheory_LatticeLocalGlobal_mem_latHat_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {F}

theorem GlobalTheory.AdelicU.mem_latHat_iff {L : Submodule (𝓞 E) (Fin n → E)} (hL : L.FG) (y : Fin n → Af F ⊗[F] E) :
    y ∈ Formalism.MainNotions.StandardLattice.latHat F E (L : Set (Fin n → E)) ↔ ∀ v, vecLoc v y ∈ latLoc F L v := by sorry
