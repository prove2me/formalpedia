-- Prove2me | Theorems.hex_7f.hex_32.Thm_PositivityTheory_Rg_BcB_CG_gel_sum
-- name    : PositivityTheory.Rg.BcB.CG.gel_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:49:49.208652+00:00
-- url     : https://prove2.me/theorems/7f32865a-2e81-50e6-9a59-16f21841de3c
-- title:
--   CG: gel sum
-- statement:
--   The CG construction uses the gel sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PActLoc.lean#L94-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PActLoc.lean#L94-L98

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

theorem PositivityTheory.Rg.BcB.CG.gel_sum {ι : Type} [Fintype ι] (s : Bool) (m : ℕ) (φ : ι → Mat n → ℂ) (b : ι → V)
    (hφ : ∀ j, ContDiffOn ℝ ∞ (φ j) (GLs n)) {g : Mat n} (hg : g ∈ GLs n) :
    gel s m (fun x => ∑ j, φ j x • b j) g = ∑ j, gel s m (φ j) g • b j := by sorry
