-- Prove2me | Theorems.hex_50.hex_89.Thm_GlobalTheory_SplitCoord_eq_leviEmb_levDual_of_gram
-- name    : GlobalTheory.SplitCoord.eq_leviEmb_levDual_of_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:31:46.193121+00:00
-- url     : https://prove2.me/theorems/5089b742-1aae-5639-8e4e-a61aa3a10a3b
-- title:
--   Split Coord: eq levi Emb lev Dual of gram
-- statement:
--   The Split Coord construction uses the eq levi Emb lev Dual of gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUnique.lean#L175-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUnique.lean#L175-L210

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
open GlobalTheory GlobalTheory.SplitCoord
open GlobalTheory.LeviGramDual

theorem GlobalTheory.SplitCoord.eq_leviEmb_levDual_of_gram (R : Type) [Field R] (m n : ℕ) (e : Ix m ≃ Fin n) (K : GL (Fin m) R)
    (l : Levi R (fun i : Fin 3 => Fin (blk3 m i))) (N' : GL (Fin n) R)
    (h : (leviEmb R e l : Matrix (Fin n) (Fin n) R)ᵀ * gam e (K : Matrix (Fin m) (Fin m) R) *
        (N' : Matrix (Fin n) (Fin n) R) = gam e (K : Matrix (Fin m) (Fin m) R)) :
    N' = leviEmb R e (levDual K l) := by sorry
