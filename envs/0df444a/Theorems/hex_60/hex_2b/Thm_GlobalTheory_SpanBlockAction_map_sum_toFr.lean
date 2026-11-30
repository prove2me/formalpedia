-- Prove2me | Theorems.hex_60.hex_2b.Thm_GlobalTheory_SpanBlockAction_map_sum_toFr
-- name    : GlobalTheory.SpanBlockAction.map_sum_toFr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:05:00.027478+00:00
-- url     : https://prove2.me/theorems/602b3d07-d114-5171-9e29-7b4dbffe9b7c
-- title:
--   Span Block Action: map sum to Fr
-- statement:
--   The Span Block Action construction uses the map sum to Fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBlockAction.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBlockAction.lean#L25-L28

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_d1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBlockAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SpanBlockAction
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
variable {O : Type} [CommRing O] {n r t : ℕ}

theorem GlobalTheory.SpanBlockAction.map_sum_toFr {k m : ℕ} (M : Fin m → Matrix (Fin k) (Fin k) O) :
    (∑ i, M i).map (toFr O) = ∑ i, (M i).map (toFr O) := by sorry
