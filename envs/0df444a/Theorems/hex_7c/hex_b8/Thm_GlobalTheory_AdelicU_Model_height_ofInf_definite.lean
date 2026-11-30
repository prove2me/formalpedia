-- Prove2me | Theorems.hex_7c.hex_b8.Thm_GlobalTheory_AdelicU_Model_height_ofInf_definite
-- name    : GlobalTheory.AdelicU.Model.height_ofInf_definite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:15:42.333032+00:00
-- url     : https://prove2.me/theorems/7cb8a349-0848-571c-b63b-12c521c3e98f
-- title:
--   Model: height of Inf definite
-- statement:
--   The Model construction uses the height of Inf definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsSelfDualAtScaled.lean#L159-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsSelfDualAtScaled.lean#L159-L166

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_5f.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSelfDualAtScaled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Model
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
variable {σ}

theorem GlobalTheory.AdelicU.Model.height_ofInf_definite (h : IsCMExt F E σ) {n : ℕ} (w : InfinitePlace F)
    (x : GArch σ (1 : Matrix (Fin n) (Fin n) E) w) : height σ 1 (embArch σ 1 w x) = 1 := by sorry
