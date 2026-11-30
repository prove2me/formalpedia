-- Prove2me | Theorems.hex_5e.hex_1b.Thm_SheetDecomposition_Fib_entPair_bij
-- name    : SheetDecomposition.Fib.entPair_bij
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:50:19.419344+00:00
-- url     : https://prove2.me/theorems/5e1b99f6-a591-59cb-a4f4-98281a034516
-- title:
--   Fib: ent Pair bij
-- statement:
--   The Fib construction uses the ent Pair bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFib.lean#L22-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFib.lean#L22-L69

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

theorem SheetDecomposition.Fib.entPair_bij : Function.Bijective (entPair : Ent (rk Ψ p q) → PairIx Ψ p q) := by sorry
