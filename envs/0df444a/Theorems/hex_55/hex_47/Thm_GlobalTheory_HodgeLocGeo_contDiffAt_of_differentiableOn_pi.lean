-- Prove2me | Theorems.hex_55.hex_47.Thm_GlobalTheory_HodgeLocGeo_contDiffAt_of_differentiableOn_pi
-- name    : GlobalTheory.HodgeLocGeo.contDiffAt_of_differentiableOn_pi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:03:36.711216+00:00
-- url     : https://prove2.me/theorems/55474c87-556c-5151-aca7-c62fa7244f11
-- title:
--   Hodge Loc Geo: cont Diff At of differentiable On pi
-- statement:
--   The Hodge Loc Geo construction uses the cont Diff At of differentiable On pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelHodgeGramHodgeFrame.lean#L19-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelHodgeGramHodgeFrame.lean#L19-L34

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_63.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramPosDefQuotientStatement
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_20.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramHodgeFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeLocGeo
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ContDiff

theorem GlobalTheory.HodgeLocGeo.contDiffAt_of_differentiableOn_pi {ι : Type} [Fintype ι] {U : Set (ι → ℂ)} (hU : IsOpen U)
    {f : (ι → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) {x : ι → ℂ} (hx : x ∈ U) : ContDiffAt ℂ ∞ f x := by sorry
