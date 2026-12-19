-- Prove2me | Theorems.hex_98.hex_1c.Thm_GlobalTheory_HeightCounting_Fin3_MvLoc_exists_moved_transfer
-- name    : GlobalTheory.HeightCounting.Fin3.MvLoc.exists_moved_transfer
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T07:04:52.288843+00:00
-- url     : https://prove2.me/theorems/981c9064-c4a3-588f-81bd-0e0110dd72a4
-- title:
--   Mv Loc: exists moved transfer
-- statement:
--   The Mv Loc construction uses the exists moved transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMovedDataStateLocalisations.lean#L98-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMovedDataStateLocalisations.lean#L98-L138

import Mathlib
import Definitions.hex_83.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistDataAgreeAcrossCoefficientsLocalized
import Definitions.hex_7e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovedRowLiftDataToFittingStages
import Definitions.hex_2a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CopyLIntegral
import Definitions.hex_24.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovedDataStateLocalisations
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_32.hex_38.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_GTAlt_transfer
import Theorems.hex_96.hex_9c.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_transfer
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_87.hex_2d.Thm_Formalism_SLP_P_transfer
import Theorems.hex_c7.hex_d2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_TransferAt_transfer
import Theorems.hex_65.hex_0b.Thm_GlobalTheory_KeyBasis_transfer
import Theorems.hex_8c.hex_7b.Thm_GlobalTheory_LevelDict_transfer
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_43.hex_bd.Thm_GlobalTheory_Reg_ChartInt_transfer
import Theorems.hex_10.hex_bb.Thm_GlobalTheory_SS_SpecialCount_transfer
import Theorems.hex_2c.hex_8e.Thm_GlobalTheory_SecLimit_IsBas_transfer
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_SecRingIso_PresMul_transfer
import Theorems.hex_36.hex_db.Thm_GlobalTheory_SharpAdjoint_transfer
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Fin3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Fin3 GlobalTheory.HeightCounting.Fin3.MvLoc
variable {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z₀ : w.Lt} {hX : B.fields.Ok} {Wt : Set B.places.Pl}
  {z₀ : Dat (w.st Z₀) w.I hX T Wt} {q : RowPk w z₀} {o o' : q.Over}

theorem GlobalTheory.HeightCounting.Fin3.MvLoc.exists_moved_transfer (s : SameGrp (B := B) (C := w.C) o.Z o'.Z) (m : Moved o) (hm : m.Coh) :
    ∃ m' : Moved o', m'.z = Dat.transfer (B := B) (C := w.C) (a := o.Z) (b := o'.Z) s m.z ∧ m'.Coh := by sorry
