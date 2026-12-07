-- Prove2me | Theorems.hex_6e.hex_2d.Thm_GlobalTheory_HoweLocal_cm_exists_moved
-- name    : GlobalTheory.HoweLocal.cm_exists_moved
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:38:17.799091+00:00
-- url     : https://prove2.me/theorems/6e2d86ac-595f-55d0-9c07-f903558cf639
-- title:
--   Howe Local: cm exists moved
-- statement:
--   The Howe Local construction uses the cm exists moved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmExistsMoved.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmExistsMoved.lean#L13-L31

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_1c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExistsMoved
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweLocal
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.HoweLocal

theorem GlobalTheory.HoweLocal.cm_exists_moved (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (h : IsCMExt F E σ) : (∃ α : E, σ α ≠ α) ∧ ∀ x, σ (σ x) = x := by sorry
