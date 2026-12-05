-- Prove2me | Theorems.hex_49.hex_5f.Thm_P2M_GlobalTheory_ThK_UnipDom_RatPt_smul_mulVec__869bb6452030
-- name    : P2M_GlobalTheory_ThK_UnipDom_RatPt_smul_mulVec__869bb6452030
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:22.61381+00:00
-- url     : https://prove2.me/theorems/495fad48-c94f-50da-838a-4448ff259c59
-- title:
--   P2 M Global Theory Th K Unip Dom Rat Pt smul mul Vec  869bb6452030: P2 M Global Theory Th K Unip Dom Rat Pt smul mul Vec  869bb6452030
-- statement:
--   The P2 M Global Theory Th K Unip Dom Rat Pt smul mul Vec  869bb6452030 construction uses the P2 M Global Theory Th K Unip Dom Rat Pt smul mul Vec  869bb6452030 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnipotentCoordinateSurjective.lean#L100-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnipotentCoordinateSurjective.lean#L100-L101

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.RatPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem P2M_GlobalTheory_ThK_UnipDom_RatPt_smul_mulVec__869bb6452030 (c : E) (M : Matrix (Fin n) (Fin n) E) (v : Fin n → E) : (c • M) *ᵥ v = c • (M *ᵥ v) := by sorry

alias «GlobalTheory».«ThK».«UnipDom».«RatPt».«smul_mulVec'» := P2M_GlobalTheory_ThK_UnipDom_RatPt_smul_mulVec__869bb6452030
