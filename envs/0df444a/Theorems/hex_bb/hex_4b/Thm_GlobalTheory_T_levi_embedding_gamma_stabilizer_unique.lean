-- Prove2me | Theorems.hex_bb.hex_4b.Thm_GlobalTheory_T_levi_embedding_gamma_stabilizer_unique
-- name    : GlobalTheory.T.levi_embedding_gamma_stabilizer_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:00:43.928809+00:00
-- url     : https://prove2.me/theorems/bb4b33fd-bd20-50bd-8e1f-2db07bf62021
-- title:
--   T: levi embedding gamma stabilizer unique
-- statement:
--   The T construction uses the levi embedding gamma stabilizer unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUniqueStatement.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUniqueStatement.lean#L10-L15

import Mathlib
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingGammaStabilizerUnique
import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_3d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingGammaStabilizerUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.levi_embedding_gamma_stabilizer_unique : ∀ (R : Type) [Field R] (m n : ℕ) (e : GlobalTheory.SplitCoord.Ix m ≃ Fin n) (K : GL (Fin m) R)
    (l : GlobalTheory.SmGL.Levi R (fun i : Fin 3 => Fin (GlobalTheory.IndLineGL.blk3 m i))) (N' : GL (Fin n) R),
    (GlobalTheory.SmGL.leviEmb R e l : Matrix (Fin n) (Fin n) R)ᵀ * GlobalTheory.SplitCoord.gam e (K : Matrix (Fin m) (Fin m) R) *
                 (N' : Matrix (Fin n) (Fin n) R) = GlobalTheory.SplitCoord.gam e (K : Matrix (Fin m) (Fin m) R) →
    N' = GlobalTheory.SmGL.leviEmb R e (GlobalTheory.SplitCoord.levDual K l) := by sorry
