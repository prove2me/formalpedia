-- Prove2me | Theorems.hex_68.hex_ea.Thm_GroundTheory_PAdicHodge_Laurent_convergesAt_trunc_Icc
-- name    : GroundTheory.PAdicHodge.Laurent.convergesAt_trunc_Icc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:32:45.174388+00:00
-- url     : https://prove2.me/theorems/68ead015-08c8-4fd3-af5a-96f5729ccfe6
-- title:
--   Laurent: converges At trunc Icc
-- statement:
--   The Laurent construction uses the converges At trunc Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaMittagLeffler.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaMittagLeffler.lean#L63-L67

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a : ℤ → K}

theorem GroundTheory.PAdicHodge.Laurent.convergesAt_trunc_Icc (a : ℤ → K) (M : ℕ) (ρ : ℝ) :
    ConvergesAt (trunc a (Set.Icc (-(M : ℤ)) M)) ρ := by sorry
