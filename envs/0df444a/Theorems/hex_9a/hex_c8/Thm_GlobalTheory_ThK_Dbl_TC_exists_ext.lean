-- Prove2me | Theorems.hex_9a.hex_c8.Thm_GlobalTheory_ThK_Dbl_TC_exists_ext
-- name    : GlobalTheory.ThK.Dbl.TC.exists_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:52.600629+00:00
-- url     : https://prove2.me/theorems/9ac82d6a-b852-53e3-9c88-496393e3722b
-- title:
--   TC: exists ext
-- statement:
--   The TC construction uses the exists ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ThConstMatch.lean#L16-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ThConstMatch.lean#L16-L38

import Definitions.hex_23.hex_63.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstInv
import Definitions.hex_e7.hex_a4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_NonZero
import Definitions.hex_54.hex_88.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstMatch
import Theorems.hex_ee.hex_b2.Thm_Formalism_IndefR_FWT_exists_ext
import Theorems.hex_97.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_RT_Inj_exists_ext
import Theorems.hex_64.hex_73.Thm_GlobalTheory_InfTypeLocal_exists_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.TC
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem GlobalTheory.ThK.Dbl.TC.exists_ext {ι : Type} (M : ι → Type) [∀ v, AddCommGroup (M v)] [∀ v, Module ℂ (M v)] {S T : Finset ι} (h : S ⊆ T)
    (z : ∀ v, M v) : ∃ e : (PiTensorProduct ℂ fun v : S => M v) →ₗ[ℂ] PiTensorProduct ℂ fun v : T => M v,
      ∀ u : ∀ v, M v, (∀ v ∉ S, u v = z v) → e (PiTensorProduct.tprod ℂ fun v : S => u v) = PiTensorProduct.tprod ℂ fun v : T => u v := by sorry
