-- Prove2me | Theorems.hex_4f.hex_a9.Thm_GlobalTheory_AdelicU_isCMExt_of_isCMField
-- name    : GlobalTheory.AdelicU.isCMExt_of_isCMField
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:23:12.267058+00:00
-- url     : https://prove2.me/theorems/4fa91e5b-fc5d-5e95-806f-3b30fb63f214
-- title:
--   Adelic U: is CMExt of is CMField
-- statement:
--   The Adelic U construction uses the is CMExt of is CMField property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L527-L530
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L527-L530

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

theorem GlobalTheory.AdelicU.isCMExt_of_isCMField (E : Type) [Field E] [NumberField E] [IsCMField E] :
    IsCMExt (maximalRealSubfield E) E (IsCMField.complexConj E : E →ₐ[maximalRealSubfield E] E) := by sorry
