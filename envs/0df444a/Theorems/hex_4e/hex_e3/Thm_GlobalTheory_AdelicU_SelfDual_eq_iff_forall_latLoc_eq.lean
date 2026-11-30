-- Prove2me | Theorems.hex_4e.hex_e3.Thm_GlobalTheory_AdelicU_SelfDual_eq_iff_forall_latLoc_eq
-- name    : GlobalTheory.AdelicU.SelfDual.eq_iff_forall_latLoc_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:51:24.425343+00:00
-- url     : https://prove2.me/theorems/4ee396f6-f859-5c45-b71a-7b9378d560eb
-- title:
--   Self Dual: eq iff forall lat Loc eq
-- statement:
--   The Self Dual construction uses the eq iff forall lat Loc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L339-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L339-L343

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

theorem GlobalTheory.AdelicU.SelfDual.eq_iff_forall_latLoc_eq (hL : Submodule.IsLattice E L) (hL' : Submodule.IsLattice E L') :
    L = L' ↔ ∀ v : HeightOneSpectrum (𝓞 F), latLoc F L v = latLoc F L' v := by sorry
