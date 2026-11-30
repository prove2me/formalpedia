-- Prove2me | Theorems.hex_d8.hex_c5.Thm_SheetDecomposition_Fib_rootOf_step
-- name    : SheetDecomposition.Fib.rootOf_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:50:33.907803+00:00
-- url     : https://prove2.me/theorems/d8c5e226-709e-52c0-ac81-65de49bb9101
-- title:
--   Fib: root Of step
-- statement:
--   The Fib construction uses the root Of step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFib.lean#L96-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFib.lean#L96-L113

import Definitions.hex_a2.hex_35.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibA
import Definitions.hex_18.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PIntNumSymm
import Definitions.hex_9e.hex_20.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open SheetDecomposition.Fib
variable {Ψ : Type} {p q : ℕ} {K : Type}

theorem SheetDecomposition.Fib.rootOf_step (x : Ψ × Fin (p + q) → K → ℤ) (t : Ψ × Fin (p + q)) : rootOf (stepDeg x) t = x t := by sorry
