-- Prove2me | Theorems.hex_98.hex_af.Thm_GlobalTheory_RatCount_nnnorm_entry_le_opNorm
-- name    : GlobalTheory.RatCount.nnnorm_entry_le_opNorm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:27:43.470259+00:00
-- url     : https://prove2.me/theorems/98af21f2-8934-5a90-b711-0b61432d81c7
-- title:
--   Rat Count: nnnorm entry le op Norm
-- statement:
--   The Rat Count construction uses the nnnorm entry le op Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelativeHeightEntryLeAdelicHeightGL.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelativeHeightEntryLeAdelicHeightGL.lean#L11-L20

import Mathlib
import Definitions.hex_01.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeHtE
import Definitions.hex_f3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelativeHeightEntryLeAdelicHeightGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.RatCount
open GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain Formalism.UG
open scoped TensorProduct NNReal

theorem GlobalTheory.RatCount.nnnorm_entry_le_opNorm {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (i j : n) :
    ‖A i j‖₊ ≤ opNorm A := by sorry
