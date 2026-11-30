-- Prove2me | Theorems.hex_9a.hex_a6.Thm_GlobalTheory_AdelicU_mem_levelAll
-- name    : GlobalTheory.AdelicU.mem_levelAll
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:22:40.089051+00:00
-- url     : https://prove2.me/theorems/9aa67671-0349-5c1b-a45f-f9adffdaab1f
-- title:
--   Adelic U: mem level All
-- statement:
--   The Adelic U construction uses the mem level All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L311-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L311-L313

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
omit [NumberField E]
variable {σ J} {L : Submodule (𝓞 E) (Fin n → E)} {S : Finset (HeightOneSpectrum (𝓞 F))}

theorem GlobalTheory.AdelicU.mem_levelAll {a : GL (Fin n) (AF F ⊗[F] E)} {g : GAd σ J} : g ∈ levelAll σ J L a ↔
    (∀ v, proj σ J v g ∈ stabLoc σ J L v) ∧ ∀ w, projArch σ J w g ∈ stabArch σ J w (bc (compInf F E w) a) := by sorry
