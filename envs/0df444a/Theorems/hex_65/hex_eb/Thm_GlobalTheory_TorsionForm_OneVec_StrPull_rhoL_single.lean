-- Prove2me | Theorems.hex_65.hex_eb.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_rhoL_single
-- name    : GlobalTheory.TorsionForm.OneVec.StrPull.rhoL_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:09:29.508489+00:00
-- url     : https://prove2.me/theorems/65eb9a31-22e9-5c1a-a83a-9ea0a61c1d6d
-- title:
--   Str Pull: rho L single
-- statement:
--   The Str Pull construction uses the rho L single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrPullOperatorEq.lean#L58-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrPullOperatorEq.lean#L58-L80

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.StrPull

theorem GlobalTheory.TorsionForm.OneVec.StrPull.rhoL_single {n g : ℕ} (S' : Finset (Fin (1 + 1))) (I : Finset (Fin g)) :
    rhoL (n := n) S' (Pi.single (join ∅ I) 1) =
      if S' = ∅ then Pi.single (join ∅ I) 1 else 0 := by sorry
