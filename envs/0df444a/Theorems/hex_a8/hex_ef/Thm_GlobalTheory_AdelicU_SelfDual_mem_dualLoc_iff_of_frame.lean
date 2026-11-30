-- Prove2me | Theorems.hex_a8.hex_ef.Thm_GlobalTheory_AdelicU_SelfDual_mem_dualLoc_iff_of_frame
-- name    : GlobalTheory.AdelicU.SelfDual.mem_dualLoc_iff_of_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:51:22.057262+00:00
-- url     : https://prove2.me/theorems/a8efd712-106b-537f-bac6-ab38e3f120c3
-- title:
--   Self Dual: mem dual Loc iff of frame
-- statement:
--   The Self Dual construction uses the mem dual Loc iff of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L254-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L254-L271

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
omit [NumberField E]
variable {σ J} {L : Submodule (𝓞 E) (Fin n → E)} {k : ℕ} {S : Matrix (Fin n) (Fin k) E}
  {Φ : Matrix (Fin k) (Fin n) E}

theorem GlobalTheory.AdelicU.SelfDual.mem_dualLoc_iff_of_frame (h1 : S * Φ = 1) (hS : ∀ j, (fun i => S i j) ∈ L)
    (hΦ : ∀ x ∈ L, ∀ j, (Φ *ᵥ x) j ∈ (algebraMap (𝓞 E) E).range) (v : HeightOneSpectrum (𝓞 F))
    (y : Fin n → Fv F v ⊗[F] E) :
    y ∈ dualLoc σ J L v ↔ ∀ j, (((S.map (σ : E →+* E))ᵀ * J).map (inclR (Fv F v)) *ᵥ y) j ∈ intLoc F E v := by sorry
