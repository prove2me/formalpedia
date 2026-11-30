-- Prove2me | Theorems.hex_86.hex_5a.Thm_GlobalTheory_CubeFib_derivation_algebraMap_perfect
-- name    : GlobalTheory.CubeFib.derivation_algebraMap_perfect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:20:26.777114+00:00
-- url     : https://prove2.me/theorems/865ade78-c7b9-46b5-b87e-935228dbdd0e
-- title:
--   Cube Fib: derivation algebra Map perfect
-- statement:
--   The Cube Fib construction uses the derivation algebra Map perfect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPowEqFractionRingOfPderivEqZero.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPowEqFractionRingOfPderivEqZero.lean#L57-L65

import Mathlib
import Definitions.hex_2e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPthRootOfDerivationZeroStatement
import Definitions.hex_7a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPowEqFractionRingOfPderivEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.CubeFib

theorem GlobalTheory.CubeFib.derivation_algebraMap_perfect {k K : Type} [Field k] [PerfectField k] (p : ℕ)
    [Fact p.Prime] [CharP k p] [Field K] [Algebra k K] (D : Derivation ℤ K K) (c : k) :
    D (algebraMap k K c) = 0 := by sorry
