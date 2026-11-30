-- Prove2me | Theorems.hex_99.hex_ad.Thm_GlobalTheory_AdelicU_SelfDual_mem_dualGlob
-- name    : GlobalTheory.AdelicU.SelfDual.mem_dualGlob
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:53:32.785133+00:00
-- url     : https://prove2.me/theorems/99ad72a8-9faa-55eb-a9c8-47ebe589c35d
-- title:
--   Self Dual: mem dual Glob
-- statement:
--   The Self Dual construction uses the mem dual Glob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L220-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L220-L221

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
omit [NumberField F] [NumberField E]

theorem GlobalTheory.AdelicU.SelfDual.mem_dualGlob {L : Submodule (𝓞 E) (Fin n → E)} {y : Fin n → E} :
    y ∈ dualGlob σ J L ↔ ∀ x ∈ L, hE σ J x y ∈ (algebraMap (𝓞 E) E).range := by sorry
