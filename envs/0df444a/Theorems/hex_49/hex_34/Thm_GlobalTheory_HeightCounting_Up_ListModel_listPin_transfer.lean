-- Prove2me | Theorems.hex_49.hex_34.Thm_GlobalTheory_HeightCounting_Up_ListModel_listPin_transfer
-- name    : GlobalTheory.HeightCounting.Up.ListModel.listPin_transfer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T09:17:54.555059+00:00
-- url     : https://prove2.me/theorems/49348f9d-7f2f-5887-abf6-9e91dd2034a7
-- title:
--   List Model: list Pin transfer
-- statement:
--   The List Model construction uses the list Pin transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonemptyGrid.lean#L25-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonemptyGrid.lean#L25-L46

import Mathlib
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_12.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistOfGrid
import Definitions.hex_4b.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyGrid
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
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
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.ListModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.Links NumberField IsDedekindDomain GlobalTheory.ChiGrid GlobalTheory.BigTop.Fun
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

theorem GlobalTheory.HeightCounting.Up.ListModel.listPin_transfer {D : D7} {I I' : Type} {Lc : LevCh D I} {Lc' : LevCh D I'} {μ0 : I'} (hL : Lc'.Is μ0) (hC : Lc'.C = Lc.C)
    {CF b : ℝ} (G : GridData Lc ⟨1, CF, b⟩) (hF : FieldHas G (embLL0 D)) (hT : GlobalTheory.LamTie.IsLamTieFull D.ntw (lamOf G))
    (P : Places Lc') (hv : P.v0 = G.pl.v0) : ListPin D Lc' CF b := by sorry
