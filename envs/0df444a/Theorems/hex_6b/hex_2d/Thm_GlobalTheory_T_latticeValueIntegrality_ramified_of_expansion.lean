-- Prove2me | Theorems.hex_6b.hex_2d.Thm_GlobalTheory_T_latticeValueIntegrality_ramified_of_expansion
-- name    : GlobalTheory.T.latticeValueIntegrality_ramified_of_expansion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:35.876962+00:00
-- url     : https://prove2.me/theorems/6b2dd97e-c228-4f90-b1e8-007c6fa71430
-- title:
--   T: lattice Value Integrality ramified of expansion
-- statement:
--   The T construction uses the lattice Value Integrality ramified of expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeValueIntegralityRamifiedOfExpansionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeValueIntegralityRamifiedOfExpansionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_eb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityRamifiedOfExpansion
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_9a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityRamifiedOfExpansionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.latticeValueIntegrality_ramified_of_expansion : GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates.Statement → Expansion → LatIntRam := by sorry
