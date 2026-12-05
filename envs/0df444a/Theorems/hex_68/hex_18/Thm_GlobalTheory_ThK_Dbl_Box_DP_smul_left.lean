-- Prove2me | Theorems.hex_68.hex_18.Thm_GlobalTheory_ThK_Dbl_Box_DP_smul_left
-- name    : GlobalTheory.ThK.Dbl.Box.DP_smul_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:40:39.654306+00:00
-- url     : https://prove2.me/theorems/68186141-602f-5cf0-9f54-5ac5952c4620
-- title:
--   Box: DP smul left
-- statement:
--   The Box construction uses the DP smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinB.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinB.lean#L43-L47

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

theorem GlobalTheory.ThK.Dbl.Box.DP_smul_left (t : ℝ) (a L) (Φ : (κ → AF F) → ℂ) : DP (t • a) (t • L) Φ = (t : ℂ) • DP a L Φ := by sorry
