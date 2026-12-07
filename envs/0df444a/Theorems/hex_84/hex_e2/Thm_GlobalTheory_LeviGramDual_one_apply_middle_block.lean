-- Prove2me | Theorems.hex_84.hex_e2.Thm_GlobalTheory_LeviGramDual_one_apply_middle_block
-- name    : GlobalTheory.LeviGramDual.one_apply_middle_block
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:31:23.118202+00:00
-- url     : https://prove2.me/theorems/84e2dd18-a002-5cd8-bdba-c3586e665bdc
-- title:
--   Levi Gram Dual: one apply middle block
-- statement:
--   The Levi Gram Dual construction uses the one apply middle block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUnique.lean#L124-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUnique.lean#L124-L129

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingGammaStabilizerUnique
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
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.SplitCoord
open Matrix GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.SplitCoord
open GlobalTheory GlobalTheory.LeviGramDual
variable {R : Type} [CommRing R]

theorem GlobalTheory.LeviGramDual.one_apply_middle_block {m : ℕ} (i j : Fin (blk3 m 1)) :
    (1 : Matrix (Ix m) (Ix m) R) ⟨1, i⟩ ⟨1, j⟩ = if i = j then 1 else 0 := by sorry
