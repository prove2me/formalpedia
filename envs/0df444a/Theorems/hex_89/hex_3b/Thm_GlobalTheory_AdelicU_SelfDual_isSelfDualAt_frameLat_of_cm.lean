-- Prove2me | Theorems.hex_89.hex_3b.Thm_GlobalTheory_AdelicU_SelfDual_isSelfDualAt_frameLat_of_cm
-- name    : GlobalTheory.AdelicU.SelfDual.isSelfDualAt_frameLat_of_cm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:51:17.797668+00:00
-- url     : https://prove2.me/theorems/893b7bb8-9f6e-5317-8a38-7c8a2d87e463
-- title:
--   Self Dual: is Self Dual At frame Lat of cm
-- statement:
--   The Self Dual construction uses the is Self Dual At frame Lat of cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L367-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L367-L381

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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta

theorem GlobalTheory.AdelicU.SelfDual.isSelfDualAt_frameLat_of_cm {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E]
    [Algebra F E] (hc : CMData F E) (V : HSpace E) (v : HeightOneSpectrum (𝓞 F)) :
    IsSelfDualAt hc.sig V.gram (frameLat V) v := by sorry
