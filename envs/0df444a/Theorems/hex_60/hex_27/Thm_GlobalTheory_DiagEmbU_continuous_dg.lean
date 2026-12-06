-- Prove2me | Theorems.hex_60.hex_27.Thm_GlobalTheory_DiagEmbU_continuous_dg
-- name    : GlobalTheory.DiagEmbU.continuous_dg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:47:59.886337+00:00
-- url     : https://prove2.me/theorems/602769e1-33f3-5e69-8634-756c431d4841
-- title:
--   Diag Emb U: continuous dg
-- statement:
--   The Diag Emb U construction uses the continuous dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousUnitaryDiagonalEmbeddingDoubled.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousUnitaryDiagonalEmbeddingDoubled.lean#L37-L38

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

theorem GlobalTheory.DiagEmbU.continuous_dg [TopologicalSpace A] : Continuous (dg (A := A) (n := n)) := by sorry
