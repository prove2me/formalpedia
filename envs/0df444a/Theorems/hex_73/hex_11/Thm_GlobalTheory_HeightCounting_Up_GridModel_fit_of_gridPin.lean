-- Prove2me | Theorems.hex_73.hex_11.Thm_GlobalTheory_HeightCounting_Up_GridModel_fit_of_gridPin
-- name    : GlobalTheory.HeightCounting.Up.GridModel.fit_of_gridPin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T08:56:42.830225+00:00
-- url     : https://prove2.me/theorems/7311fd72-6e38-5c49-8bb0-a7fa947786c0
-- title:
--   Grid Model: fit of grid Pin
-- statement:
--   The Grid Model construction uses the fit of grid Pin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SettingsFormsExistOfGrid.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SettingsFormsExistOfGrid.lean#L64-L68

import Mathlib
import Definitions.hex_5d.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistGrid
import Definitions.hex_8b.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyGridDataIff
import Definitions.hex_12.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistOfGrid
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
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
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.GridModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.Links NumberField IsDedekindDomain GlobalTheory.ChiGrid GlobalTheory.BigTop.Fun
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR GlobalTheory.BigTop
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}

theorem GlobalTheory.HeightCounting.Up.GridModel.fit_of_gridPin (p : PtAt ex Csz) {μ0} (hL : p.R.toRealDat.toLevCh.Is μ0) {CF CF' : ℝ} (h : CF ≤ CF') (hb : 1 ≤ L.sc.b)
    (hp : GridPin D p.R.toRealDat.toLevCh CF' L.sc.b) {xd v0 rep} (ht : GlobalTheory.EX.TwistAt L ex.nch xd v0 rep)
    (h1 : ValLL0 D p.R.C) (h3 : Formalism.L2.Host.PsiChoiceCompatible D p.R.C ex.nch p.Tp) : ∃ G : Grid p CF, GridFit p G := by sorry
