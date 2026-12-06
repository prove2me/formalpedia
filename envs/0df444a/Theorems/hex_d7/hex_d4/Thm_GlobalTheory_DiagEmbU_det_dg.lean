-- Prove2me | Theorems.hex_d7.hex_d4.Thm_GlobalTheory_DiagEmbU_det_dg
-- name    : GlobalTheory.DiagEmbU.det_dg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:48:42.896576+00:00
-- url     : https://prove2.me/theorems/d7d41da3-36e0-507f-b90e-0fb0e79d7f4d
-- title:
--   Diag Emb U: det dg
-- statement:
--   The Diag Emb U construction uses the det dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousUnitaryDiagonalEmbeddingDoubled.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousUnitaryDiagonalEmbeddingDoubled.lean#L34-L35

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaTApply
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousUnitaryDiagonalEmbeddingDoubled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.DiagEmbU
variable {A : Type} [CommRing A] {n : ℕ}

theorem GlobalTheory.DiagEmbU.det_dg (M : Matrix (Fin n) (Fin n) A) : (dg M).det = M.det := by sorry
