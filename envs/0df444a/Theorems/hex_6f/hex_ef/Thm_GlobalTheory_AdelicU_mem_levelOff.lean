-- Prove2me | Theorems.hex_6f.hex_ef.Thm_GlobalTheory_AdelicU_mem_levelOff
-- name    : GlobalTheory.AdelicU.mem_levelOff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:22:41.663131+00:00
-- url     : https://prove2.me/theorems/6fefaba9-96a0-5a3f-b2cc-262fc2db4ea3
-- title:
--   Adelic U: mem level Off
-- statement:
--   The Adelic U construction uses the mem level Off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L287-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L287-L289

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

theorem GlobalTheory.AdelicU.mem_levelOff {g : GAd σ J} : g ∈ levelOff σ J L S ↔
    g ∈ finPts σ J ∧ (∀ v ∈ S, proj σ J v g = 1) ∧ ∀ v ∉ S, proj σ J v g ∈ stabLoc σ J L v := by sorry
