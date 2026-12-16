-- Prove2me | Theorems.hex_c8.hex_ba.Thm_GlobalTheory_Svd_modelsAt_tr
-- name    : GlobalTheory.Svd.modelsAt_tr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:15:54.690245+00:00
-- url     : https://prove2.me/theorems/c8ba423a-71fa-5e74-a5a9-b19ea5c1ccbd
-- title:
--   Svd: models At tr
-- statement:
--   The Svd construction uses the models At tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TuplesLocalModelsOfOtherDivisionLatticesHeights.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TuplesLocalModelsOfOtherDivisionLatticesHeights.lean#L12-L18

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_0f.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteAdmissibleIndepDivisionLatticesStatement
import Definitions.hex_8d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeChainComparisonIndepDivisionLatticesStatement
import Definitions.hex_77.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TuplesLocalModelsOfOtherDivisionLatticesHeights
import Theorems.hex_25.hex_38.Thm_Formalism_L2_DIV_QLocJoint_div
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_a1.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_div
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Svd
set_option maxHeartbeats 800000

theorem GlobalTheory.Svd.modelsAt_tr : ∀ (D : D7) (O : Obj D) (N : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) (h : D.what₂.Word → ℝ),
    ModelsAt D O → ModelsAt (setDiv D N h) (O.tr N h) := by sorry
