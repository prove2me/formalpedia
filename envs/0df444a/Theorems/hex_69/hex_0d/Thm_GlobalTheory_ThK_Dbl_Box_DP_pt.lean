-- Prove2me | Theorems.hex_69.hex_0d.Thm_GlobalTheory_ThK_Dbl_Box_DP_pt
-- name    : GlobalTheory.ThK.Dbl.Box.DP_pt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:26:26.623909+00:00
-- url     : https://prove2.me/theorems/690de6af-6cbf-52e0-974f-37ad3d62d2da
-- title:
--   Box: DP pt
-- statement:
--   The Box construction uses the DP pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinB.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinB.lean#L59-L62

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

theorem GlobalTheory.ThK.Dbl.Box.DP_pt {Φ : (κ → AF F) → ℂ} {y : κ → Af F} {f : SInf F κ} (e : ∀ x, Φ (pt x y) = f x) (a L x) :
    DP a L Φ (pt x y) = dop a L f x := by sorry
