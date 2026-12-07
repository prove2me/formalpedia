-- Prove2me | Theorems.hex_ad.hex_43.Thm_GlobalTheory_ThK_Dbl_hasProd_off
-- name    : GlobalTheory.ThK.Dbl.hasProd_off
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:16:18.527521+00:00
-- url     : https://prove2.me/theorems/ad43049b-5d6c-5a5a-8ef4-07b04f4b6e76
-- title:
--   Dbl: has Prod off
-- statement:
--   The Dbl construction uses the has Prod off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BotAsm.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BotAsm.lean#L48-L56

import Mathlib
import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_f0.hex_8b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsHeckeLOfCompleted
import Definitions.hex_46.hex_0b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BotAsm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {m n : ℕ}
variable {Y : Spc F E n} {A : Spc F E m}

theorem GlobalTheory.ThK.Dbl.hasProd_off {χ : Chr F E} {T : Finset (Pl F)} (h : ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ T → ¬ UnrAt χ w)
    {z : ℂ} (hz : 1 < z.re) : HasProd (fun v : {v : Pl F // v ∉ T} => Lv (charFam χ) v.1 z) (charL χ (∅ : Set (Pl F)) z) := by sorry
