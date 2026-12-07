-- Prove2me | Theorems.hex_8f.hex_3c.Thm_GlobalTheory_ThK_Dbl_Box_isSec_of
-- name    : GlobalTheory.ThK.Dbl.Box.isSec_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:16:39.947178+00:00
-- url     : https://prove2.me/theorems/8f3c1efc-aa9c-5d6b-81d9-e39fd5b7df17
-- title:
--   Box: is Sec of
-- statement:
--   The Box construction uses the is Sec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxSec.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxSec.lean#L19-L25

import Mathlib
import Definitions.hex_df.hex_a6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinC
import Definitions.hex_c5.hex_57.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SecLaw
import Definitions.hex_d4.hex_b7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ContinuousFlat
import Definitions.hex_8d.hex_ea.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxSec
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {κ β : Type} [Fintype κ] [Fintype β] {m n : ℕ}
variable {A : Spc F E m} {Y : Spc F E n} {B : Base F E}

theorem GlobalTheory.ThK.Dbl.Box.isSec_of {dd} {χ : Chr F E} {om S l} (h : IsDbl (σ := σ) (A := A) (Y := Y) (κ := κ ⊕ κ) B.ψ dd χ om S l)
    {K : Subgroup (G2 σ Y)} {Φ} (hΦ : Φ ∈ kfin om K) : IsSec K χ (((m : ℂ) - n) / 2) fun x => l (om x Φ) := by sorry
