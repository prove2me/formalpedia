-- Prove2me | Theorems.hex_77.hex_4a.Thm_GlobalTheory_T_splittingSieve_mem_etaleTopology
-- name    : GlobalTheory.T.splittingSieve_mem_etaleTopology
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:36:36.765765+00:00
-- url     : https://prove2.me/theorems/774ad454-7804-556a-9433-63e6ad966c58
-- title:
--   T: splitting Sieve mem etale Topology
-- statement:
--   The T construction uses the splitting Sieve mem etale Topology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplittingSieveMemEtaleTopologyStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplittingSieveMemEtaleTopologyStatement.lean#L7-L8

import Mathlib
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingSieveMemEtaleTopology
import Mathlib
import Definitions.hex_72.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoveringOfForallMem
import Definitions.hex_5f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingSieveMemEtaleTopologyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.splittingSieve_mem_etaleTopology : ∀ {Z X S : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [Etale f] (x : S ⟶ X), GlobalTheory.EtC.Tr.splitSieve f x ∈ Scheme.etaleTopology S := by sorry
