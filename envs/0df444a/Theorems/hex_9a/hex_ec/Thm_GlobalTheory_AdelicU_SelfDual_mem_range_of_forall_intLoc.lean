-- Prove2me | Theorems.hex_9a.hex_ec.Thm_GlobalTheory_AdelicU_SelfDual_mem_range_of_forall_intLoc
-- name    : GlobalTheory.AdelicU.SelfDual.mem_range_of_forall_intLoc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:52:31.430084+00:00
-- url     : https://prove2.me/theorems/9aec17cc-a209-5e13-a823-63c868affb9a
-- title:
--   Self Dual: mem range of forall int Loc
-- statement:
--   The Self Dual construction uses the mem range of forall int Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L94-L101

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

theorem GlobalTheory.AdelicU.SelfDual.mem_range_of_forall_intLoc {e : E}
    (h : ∀ v : HeightOneSpectrum (𝓞 F), inclR (Fv F v) e ∈ intLoc F E v) : e ∈ (algebraMap (𝓞 E) E).range := by sorry
