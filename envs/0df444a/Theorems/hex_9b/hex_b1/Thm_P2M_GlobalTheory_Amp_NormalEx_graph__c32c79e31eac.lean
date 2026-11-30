-- Prove2me | Theorems.hex_9b.hex_b1.Thm_P2M_GlobalTheory_Amp_NormalEx_graph__c32c79e31eac
-- name    : P2M_GlobalTheory_Amp_NormalEx_graph__c32c79e31eac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:05:13.133792+00:00
-- url     : https://prove2.me/theorems/9bb168d6-e10e-5cb4-ab37-5477d42f9e16
-- title:
--   P2 M Global Theory Amp Normal Ex graph  c32c79e31eac: P2 M Global Theory Amp Normal Ex graph  c32c79e31eac
-- statement:
--   The P2 M Global Theory Amp Normal Ex graph  c32c79e31eac construction uses the P2 M Global Theory Amp Normal Ex graph  c32c79e31eac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRadicalNormalFormPairOfFlags.lean#L207-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRadicalNormalFormPairOfFlags.lean#L207-L236

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRadicalNormalFormPairOfFlags
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.Rad
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NormalEx
variable {k r : ℕ}

theorem P2M_GlobalTheory_Amp_NormalEx_graph__c32c79e31eac (u : Fin r → Fin (2 * r + k + 1) → ℂ) (hiso : ∀ a b, herm (Hpk k r) (u a) (u b) = 0)
    (Z : Matrix (Fin r) (Fin r) ℂ) (hZ : Z.det ≠ 0) (hs : ∀ a b, u b (esI k r a) = Z a b) :
    ∃ q : PPar k r, (∀ b, pOf k r q *ᵥ u b ∈ Xst k r) ∧
      ∀ z, inWb k r z → (∀ b, herm (Hpk k r) z (u b) = 0) → pOf k r q *ᵥ z = z := by sorry

alias «GlobalTheory».«Amp».«NormalEx».«graph'» := P2M_GlobalTheory_Amp_NormalEx_graph__c32c79e31eac
