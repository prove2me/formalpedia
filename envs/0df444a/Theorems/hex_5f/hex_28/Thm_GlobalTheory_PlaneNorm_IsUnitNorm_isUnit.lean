-- Prove2me | Theorems.hex_5f.hex_28.Thm_GlobalTheory_PlaneNorm_IsUnitNorm_isUnit
-- name    : GlobalTheory.PlaneNorm.IsUnitNorm.isUnit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:16:22.231254+00:00
-- url     : https://prove2.me/theorems/5f28a860-fffe-5493-a8bd-009aeade3e0b
-- title:
--   Is Unit Norm: is Unit
-- statement:
--   The Is Unit Norm construction uses the is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitNormOne.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitNormOne.lean#L23-L26

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
open GlobalTheory GlobalTheory.PlaneNorm
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.PlaneNorm.IsUnitNorm.isUnit {R : Type} [CommRing R] [Algebra F R] {σ : E →ₐ[F] E} {a : R ⊗[F] E}
    (h : IsUnitNorm R σ a) : IsUnit a := by sorry
