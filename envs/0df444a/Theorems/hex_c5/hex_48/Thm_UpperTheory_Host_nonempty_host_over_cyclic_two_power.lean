-- Prove2me | Theorems.hex_c5.hex_48.Thm_UpperTheory_Host_nonempty_host_over_cyclic_two_power
-- name    : UpperTheory.Host.nonempty_host_over_cyclic_two_power
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:36:42.956927+00:00
-- url     : https://prove2.me/theorems/c548850d-ea4b-501c-8a45-21b2d8a52c05
-- title:
--   Host: nonempty host over cyclic two power
-- statement:
--   The Host construction uses the nonempty host over cyclic two power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExistsHost.lean#L185-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExistsHost.lean#L185-L187

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_00.hex_6c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
open scoped Pointwise

theorem UpperTheory.Host.nonempty_host_over_cyclic_two_power (R : Ranks) (hφ : R.toFrame = Formalism.HC.cyclicFrame R.e) (he : 2 ≤ R.e) : Nonempty (Host R) := by sorry
