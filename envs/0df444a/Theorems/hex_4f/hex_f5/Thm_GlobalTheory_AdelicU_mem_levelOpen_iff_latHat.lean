-- Prove2me | Theorems.hex_4f.hex_f5.Thm_GlobalTheory_AdelicU_mem_levelOpen_iff_latHat
-- name    : GlobalTheory.AdelicU.mem_levelOpen_iff_latHat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:22:38.73715+00:00
-- url     : https://prove2.me/theorems/4ff5ab40-212e-595c-94c2-f604f96093dc
-- title:
--   Adelic U: mem level Open iff lat Hat
-- statement:
--   The Adelic U construction uses the mem level Open iff lat Hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L337-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L337-L354

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.AdelicU.mem_levelOpen_iff_latHat {L : Submodule (𝓞 E) (Fin n → E)} (hL : L.FG) (g : GAd σ J) :
    g ∈ levelOpen σ J L ↔ ∀ y, y ∈ Formalism.MainNotions.StandardLattice.latHat F E (L : Set (Fin n → E)) ↔
      (Formalism.MainNotions.StandardLattice.finMat σ J g).mulVec y ∈ Formalism.MainNotions.StandardLattice.latHat F E (L : Set (Fin n → E)) := by sorry
