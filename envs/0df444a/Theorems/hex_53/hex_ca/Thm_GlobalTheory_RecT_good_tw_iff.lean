-- Prove2me | Theorems.hex_53.hex_ca.Thm_GlobalTheory_RecT_good_tw_iff
-- name    : GlobalTheory.RecT.good_tw_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:30:50.981898+00:00
-- url     : https://prove2.me/theorems/53ca8146-d5d5-560c-a4b2-b09b9161afe3
-- title:
--   Rec T: good tw iff
-- statement:
--   The Rec T construction uses the good tw iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodToralTwistStable.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodToralTwistStable.lean#L33-L34

import Mathlib
import Definitions.hex_42.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecTExists
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodToralTwistStable
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open GlobalTheory GlobalTheory.RecT
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.RecT.good_tw_iff (x : IrrGL k) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) : Good (x.tw χ hχ) ↔ Good x := by sorry
