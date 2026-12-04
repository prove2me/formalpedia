-- Prove2me | Theorems.hex_6e.hex_9e.Thm_GlobalTheory_ThK_Dbl_Box_schr_pt
-- name    : GlobalTheory.ThK.Dbl.Box.schr_pt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:32:17.44159+00:00
-- url     : https://prove2.me/theorems/6e9ec8e6-99d0-5637-bcef-5d9b208af118
-- title:
--   Box: schr pt
-- statement:
--   The Box construction uses the schr pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinB.lean#L91-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinB.lean#L91-L105

import Mathlib
import Definitions.hex_93.hex_b2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinA
import Definitions.hex_17.hex_fa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}

theorem GlobalTheory.ThK.Dbl.Box.schr_pt (hψ : IsStd ψ) {w : (κ → AF F) × (κ → AF F)} (hw : At (evI F) w) (Ψ : (κ → AF F) → ℂ) (t : ℝ) (x y) :
    schr ψ (realAd F t • w) Ψ (pt x y) = hl (nf w.1) (linForm (nf w.2)) t (fun x => Ψ (pt x y)) x := by sorry
