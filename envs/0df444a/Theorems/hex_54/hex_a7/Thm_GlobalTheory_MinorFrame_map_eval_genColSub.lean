-- Prove2me | Theorems.hex_54.hex_a7.Thm_GlobalTheory_MinorFrame_map_eval_genColSub
-- name    : GlobalTheory.MinorFrame.map_eval_genColSub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:34:15.226703+00:00
-- url     : https://prove2.me/theorems/54a7e79b-be61-48c5-a453-17840fa3826a
-- title:
--   Minor Frame: map eval gen Col Sub
-- statement:
--   The Minor Frame construction uses the map eval gen Col Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColSubEqDetCharSmulOfMemInv.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColSubEqDetCharSmulOfMemInv.lean#L17-L24

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_cc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSubEqDetCharSmulOfMemInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open GlobalTheory GlobalTheory.MinorFrame
open MvPolynomial
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.MinorFrame.map_eval_genColSub {d a : ℕ} (g : ι → Matrix (Fin a) (Fin a) ℂ) (P : Pol ι d a) :
    map (eval fun x : ι × Fin a × Fin a => g x.1 x.2.1 x.2.2) (genColSub d a P) = colSub g P := by sorry
