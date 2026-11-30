-- Prove2me | Theorems.hex_c6.hex_97.Thm_GroundTheory_PAdicHodge_Laurent_eq_single_cmul_domTail
-- name    : GroundTheory.PAdicHodge.Laurent.eq_single_cmul_domTail
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:10:37.092804+00:00
-- url     : https://prove2.me/theorems/c697de6f-daa0-525f-9bf8-af968b3e7bfb
-- title:
--   Laurent: eq single cmul dom Tail
-- statement:
--   The Laurent construction uses the eq single cmul dom Tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L201-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L201-L210

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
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
variable {a b : ℤ → K} {ρ : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.eq_single_cmul_domTail {N : ℤ} (hN : a N ≠ 0) :
    a = cmul (Pi.single N (a N)) (Pi.single 0 1 + domTail a N) := by sorry
