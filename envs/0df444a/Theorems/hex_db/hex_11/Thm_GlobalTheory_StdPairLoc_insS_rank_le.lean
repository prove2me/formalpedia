-- Prove2me | Theorems.hex_db.hex_11.Thm_GlobalTheory_StdPairLoc_insS_rank_le
-- name    : GlobalTheory.StdPairLoc.insS_rank_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:05:49.13583+00:00
-- url     : https://prove2.me/theorems/db114978-de1d-553f-8ad5-1f39a9dde9b2
-- title:
--   Std Pair Loc: ins S rank le
-- statement:
--   The Std Pair Loc construction uses the ins S rank le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankInsertLeAddTwo.lean#L11-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankInsertLeAddTwo.lean#L11-L62

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_ef.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankInsertLeAddTwo
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
open GlobalTheory GlobalTheory.StdPairLoc

theorem GlobalTheory.StdPairLoc.insS_rank_le {R : Type} [Field R] {a b : ℕ} (Y : Matrix (Fin b) (Fin (a + b)) R)
    (r : Fin (a + (b + 2)) → R) (c : Fin b → R) (x : R) :
    (insS Y r c x).rank ≤ Y.rank + 2 := by sorry
