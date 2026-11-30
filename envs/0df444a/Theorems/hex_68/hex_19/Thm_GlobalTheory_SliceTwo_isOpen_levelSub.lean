-- Prove2me | Theorems.hex_68.hex_19.Thm_GlobalTheory_SliceTwo_isOpen_levelSub
-- name    : GlobalTheory.SliceTwo.isOpen_levelSub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:58:55.245541+00:00
-- url     : https://prove2.me/theorems/6819b07f-6d57-5ead-a9ba-d5739ca32953
-- title:
--   Slice Two: is Open level Sub
-- statement:
--   The Slice Two construction uses the is Open level Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenDiagonalSliceLevelSubgroup.lean#L11-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenDiagonalSliceLevelSubgroup.lean#L11-L44

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
import Definitions.hex_b1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenDiagonalSliceLevelSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.SliceTwo
open GlobalTheory.LeviGA

theorem GlobalTheory.SliceTwo.isOpen_levelSub : ∀ (E : Type) [Field E] [NumberField E] (a r : ℕ) (hr : r ≤ a) (t : GL (Fin a) (Af E))
    (L : Subgroup (GL (Fin a) (Af E))), IsOpen (L : Set (GL (Fin a) (Af E))) →
      IsOpen (GlobalTheory.SliceTwo.levelSub hr t L : Set (GL (Fin (a - r)) (Af E))) := by sorry
