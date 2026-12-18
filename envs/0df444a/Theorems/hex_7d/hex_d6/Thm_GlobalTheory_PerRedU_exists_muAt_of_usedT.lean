-- Prove2me | Theorems.hex_7d.hex_d6.Thm_GlobalTheory_PerRedU_exists_muAt_of_usedT
-- name    : GlobalTheory.PerRedU.exists_muAt_of_usedT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:54:47.768013+00:00
-- url     : https://prove2.me/theorems/7dd672cf-650e-529a-82bf-15aa6985ad4c
-- title:
--   Per Red U: exists mu At of used T
-- statement:
--   The Per Red U construction uses the exists mu At of used T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdmissiblePeriodTwistsReductionPlaceTuples.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdmissiblePeriodTwistsReductionPlaceTuples.lean#L41-L43

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPerTw
import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPtTw
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Definitions.hex_49.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissiblePeriodTwistsReductionPlaceTuples
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField
open GlobalTheory GlobalTheory.PerRedU

theorem GlobalTheory.PerRedU.exists_muAt_of_usedT {D : D7} {μ : D.what₂.Tup} (hU : Formalism.MainNotions.LocalQuadraticParts.UsedT D μ) (hμ : μ ≠ D.what₂.mu0) :
    ∃ w, μ = D.what₂.muAt w := by sorry
