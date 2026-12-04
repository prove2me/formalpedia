-- Prove2me | Theorems.hex_4d.hex_72.Thm_P2M_GlobalTheory_CommonQuot_isKC_pos__16ffb3a07d0e
-- name    : P2M_GlobalTheory_CommonQuot_isKC_pos__16ffb3a07d0e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:41:51.520197+00:00
-- url     : https://prove2.me/theorems/4d72f447-1eb6-5794-b7ea-3cb362afbf5e
-- title:
--   P2 M Global Theory Common Quot is KC pos  16ffb3a07d0e: P2 M Global Theory Common Quot is KC pos  16ffb3a07d0e
-- statement:
--   The P2 M Global Theory Common Quot is KC pos  16ffb3a07d0e construction uses the P2 M Global Theory Common Quot is KC pos  16ffb3a07d0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L32-L36

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

theorem P2M_GlobalTheory_CommonQuot_isKC_pos__16ffb3a07d0e {a b : Ix p q} (hab : posC a b) : IsKC (Eab a b) := by sorry

alias «GlobalTheory».«CommonQuot».«isKC_pos'» := P2M_GlobalTheory_CommonQuot_isKC_pos__16ffb3a07d0e
