-- Prove2me | Theorems.hex_c5.hex_7a.Thm_PositivityTheory_ThKG_Loc_Cone_Fin_int_fin
-- name    : PositivityTheory.ThKG.Loc.Cone.Fin.int_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T22:47:39.728194+00:00
-- url     : https://prove2.me/theorems/c57a74ae-b9d6-5eb6-8f82-bcfe1023119a
-- title:
--   Fin: int fin
-- statement:
--   The Fin construction uses the int fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/PureCancel.lean#L19-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/PureCancel.lean#L19-L50

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_7a.hex_2c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Vaceigen
import Definitions.hex_d3.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Kcompact
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_d6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalImageLatticeSupportedAtPlace
import Definitions.hex_37.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeAtFinitePlaceEqIntegralSpanGenerato
import Definitions.hex_10.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzBruhatSchroedingerFixedLocalField
import Definitions.hex_55.hex_7f.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_PureCancel
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Fin
open scoped TensorProduct NNReal Matrix nonZeroDivisors GlobalTheory.VacAny Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LatVac
open GlobalTheory.Doubling (absE)

theorem PositivityTheory.ThKG.Loc.Cone.Fin.int_fin {α Y : Type} [MeasurableSpace α] (μ : Measure α) (G : α → Y → ℂ) (w : α → ℂ) (hf : (Set.range G).Finite)
    (hm : ∀ g, MeasurableSet {a | G a = g}) (D : Set α) (hD : ∀ a ∉ D, G a = 0) (hw : IntegrableOn w D μ)
    (S : Submodule ℂ (Y → ℂ)) (hS : ∀ a, G a ∈ S) :
    (∀ y, Integrable (fun a => G a y * w a) μ) ∧ (fun y => ∫ a, G a y * w a ∂μ) ∈ S := by sorry
