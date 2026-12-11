-- Prove2me | Theorems.hex_5c.hex_0b.Thm_GlobalTheory_EvExtend_val_lt_one_iff
-- name    : GlobalTheory.EvExtend.val_lt_one_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T11:40:37.377991+00:00
-- url     : https://prove2.me/theorems/5c0b3cce-df68-533d-b7bf-7ce1bab84807
-- title:
--   Ev Extend: val lt one iff
-- statement:
--   The Ev Extend construction uses the val lt one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdeleEmbeddingExtension.lean#L47-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdeleEmbeddingExtension.lean#L47-L55

import Mathlib
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
import Definitions.hex_68.hex_3b.Def_ReciprocityTheory_ReductiveGroups_LatticeEmbeddings_IotaPlace
import Definitions.hex_a0.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdeleEmbeddingExtension
import Theorems.hex_04.hex_4e.Thm_P2M_Formalism_BasicNotions_Examples__LB_val_lt_one_iff_ff0494b5971d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.EvExtend
variable {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.EvExtend.val_lt_one_iff (φ : F →+* PadicAlgCl l) (x : F) : (placeOf φ).valuation F x < 1 ↔ ‖φ x‖ < 1 := by sorry
