-- Prove2me | Theorems.hex_6a.hex_6e.Thm_PositivityTheory_Rg_BcB_CG_Eu_congr
-- name    : PositivityTheory.Rg.BcB.CG.Eu_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:48:57.950045+00:00
-- url     : https://prove2.me/theorems/6a6ee2b7-fae7-5f4d-b3ae-94a5b7013531
-- title:
--   CG: Eu congr
-- statement:
--   The CG construction uses the Eu congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PActLoc.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PActLoc.lean#L54-L57

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Definitions.hex_a3.hex_20.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PActLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Topology
open GlobalTheory.CuspRep PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC.Bridge (along atW)
open scoped ContDiff Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem PositivityTheory.Rg.BcB.CG.Eu_congr (s : Bool) (a b : Fin n) {f₁ f₂ : Mat n → V} (h : Set.EqOn f₁ f₂ (GLs n)) :
    Set.EqOn (Eu s a b f₁) (Eu s a b f₂) (GLs n) := by sorry
