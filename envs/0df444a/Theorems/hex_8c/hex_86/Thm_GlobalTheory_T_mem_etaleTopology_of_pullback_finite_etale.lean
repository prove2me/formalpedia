-- Prove2me | Theorems.hex_8c.hex_86.Thm_GlobalTheory_T_mem_etaleTopology_of_pullback_finite_etale
-- name    : GlobalTheory.T.mem_etaleTopology_of_pullback_finite_etale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:29:12.436478+00:00
-- url     : https://prove2.me/theorems/8c86676a-66ac-5332-a3f3-255f13c49142
-- title:
--   T: mem etale Topology of pullback finite etale
-- statement:
--   The T construction uses the mem etale Topology of pullback finite etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemEtaleTopologyOfPullbackFiniteEtaleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemEtaleTopologyOfPullbackFiniteEtaleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemEtaleTopologyOfPullbackFiniteEtale
import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_69.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemEtaleTopologyOfPullbackFiniteEtaleStatement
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

theorem GlobalTheory.T.mem_etaleTopology_of_pullback_finite_etale : ∀ {Z X : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [Etale f] (T : Sieve X), T.pullback f ∈ Scheme.etaleTopology Z → (∀ {V : Scheme.{0}} (v : V ⟶ X), IsEmpty (pullback f v : Scheme.{0}) → T v) → T ∈ Scheme.etaleTopology X := by sorry
