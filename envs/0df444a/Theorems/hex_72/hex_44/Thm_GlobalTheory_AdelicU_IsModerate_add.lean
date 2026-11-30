-- Prove2me | Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
-- name    : GlobalTheory.AdelicU.IsModerate.add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:23:11.614133+00:00
-- url     : https://prove2.me/theorems/7244796f-c7ea-5c37-ae22-4b21f2addebe
-- title:
--   Is Moderate: add
-- statement:
--   The Is Moderate construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L448-L455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L448-L455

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

theorem GlobalTheory.AdelicU.IsModerate.add {G X : Type*} [SeminormedAddGroup X] {ht : G → ℝ≥0} (h1 : ∀ g, 1 ≤ ht g) {f f' : G → X}
    (h : IsModerate ht f) (h' : IsModerate ht f') : IsModerate ht (f + f') := by sorry
