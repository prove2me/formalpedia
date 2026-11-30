-- Prove2me | Theorems.hex_b3.hex_ae.Thm_GlobalTheory_AdelicU_SelfDual_eventually_mem_latLoc
-- name    : GlobalTheory.AdelicU.SelfDual.eventually_mem_latLoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:51:22.019206+00:00
-- url     : https://prove2.me/theorems/b3ae3ef0-db8c-5d27-8b0c-0ae228a8d0f4
-- title:
--   Self Dual: eventually mem lat Loc
-- statement:
--   The Self Dual construction uses the eventually mem lat Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L319-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L319-L325

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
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
variable {σ J} {L L' : Submodule (𝓞 E) (Fin n → E)}

theorem GlobalTheory.AdelicU.SelfDual.eventually_mem_latLoc (hL : Submodule.IsLattice E L) (y : Fin n → E) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, (fun i => inclR (Fv F v) (y i)) ∈ latLoc F L v := by sorry
