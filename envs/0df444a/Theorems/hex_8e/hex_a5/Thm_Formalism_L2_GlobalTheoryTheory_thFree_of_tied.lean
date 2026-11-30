-- Prove2me | Theorems.hex_8e.hex_a5.Thm_Formalism_L2_GlobalTheoryTheory_thFree_of_tied
-- name    : Formalism.L2.GlobalTheoryTheory.thFree_of_tied
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:27:55.167889+00:00
-- url     : https://prove2.me/theorems/8ea5a1c3-9143-5193-b961-77f09dd9f9d1
-- title:
--   Global Theory Theory: th Free of tied
-- statement:
--   The Global Theory Theory construction uses the th Free of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LinkTiesTh.lean#L61-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LinkTiesTh.lean#L61-L75

import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesOm
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory NumberField

theorem Formalism.L2.GlobalTheoryTheory.thFree_of_tied {D : D7} {δ : ℂ} {e : TaylorLogMetric.FamE D} (h : ThetaCompatible D δ e) (hp : ThPow D δ e) : ThFree D := by sorry
