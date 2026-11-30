-- Prove2me | Theorems.hex_6f.hex_f7.Thm_GlobalTheory_OrbitTerm_SplitStab_tail_mulVec_of_col
-- name    : GlobalTheory.OrbitTerm.SplitStab.tail_mulVec_of_col
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:08:12.695701+00:00
-- url     : https://prove2.me/theorems/6ff7a3c6-c1c6-564e-956e-0a2f91551415
-- title:
--   Split Stab: tail mul Vec of col
-- statement:
--   The Split Stab construction uses the tail mul Vec of col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemLatticeAutSplitIffFirstColSingle.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemLatticeAutSplitIffFirstColSingle.lean#L22-L27

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_7f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemLatticeAutSplitIffFirstColSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
open GlobalTheory GlobalTheory.OrbitTerm GlobalTheory.OrbitTerm.SplitStab
variable {E : Type} [Field E] {k : ℕ}

theorem GlobalTheory.OrbitTerm.SplitStab.tail_mulVec_of_col (M : Matrix (Fin (k + 1)) (Fin (k + 1)) E)
    (h : ∀ a, M a 0 = if a = 0 then 1 else 0) (y : Fin (k + 1) → E) :
    Fin.tail (M *ᵥ y) = M.submatrix Fin.succ Fin.succ *ᵥ Fin.tail y := by sorry
