-- Prove2me | Theorems.hex_5c.hex_77.Thm_GlobalTheory_UnitaryTransvection_intE_nat
-- name    : GlobalTheory.UnitaryTransvection.intE_nat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:45:11.146055+00:00
-- url     : https://prove2.me/theorems/5c776264-0d4b-5dc8-b1d4-f3c333b1bd89
-- title:
--   Unitary Transvection: int E nat
-- statement:
--   The Unitary Transvection construction uses the int E nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryTransvectionMovesLatticeAtPrime.lean#L50-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryTransvectionMovesLatticeAtPrime.lean#L50-L50

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_f5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTransvectionMovesLatticeAtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.UnitaryTransvection

theorem GlobalTheory.UnitaryTransvection.intE_nat (D : D7) (m : ℕ) : IntE D (m : D.host.E) := by sorry
