-- Prove2me | Theorems.hex_8c.hex_78.Thm_GlobalTheory_UnipFlagCore_sandwich_eq_zero
-- name    : GlobalTheory.UnipFlagCore.sandwich_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:13:44.866237+00:00
-- url     : https://prove2.me/theorems/8c780da8-32aa-5f12-b027-07f7b24f8179
-- title:
--   Unip Flag Core: sandwich eq zero
-- statement:
--   The Unip Flag Core construction uses the sandwich eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CocompactOfMemIffAdelic.lean#L332-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CocompactOfMemIffAdelic.lean#L332-L344

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.UnipFlagCore
open Matrix

theorem GlobalTheory.UnipFlagCore.sandwich_eq_zero {A : Type} [CommRing A] {n r : ℕ} {C : Matrix (Fin n) (Fin r) A} {L : Matrix (Fin r) (Fin n) A}
    (hL : L * C = 1) (m : Matrix (Fin n) (Fin n) A) (i j : Fin r) :
    C * single j j (1 : A) * L * m * (C * single i i (1 : A) * L) = 0 ↔ (L * m * C) j i = 0 := by sorry
