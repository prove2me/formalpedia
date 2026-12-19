-- Prove2me | Theorems.hex_a1.hex_31.Thm_UpperTheory_V_Af_Smo_killP
-- name    : UpperTheory.V.Af.Smo.killP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:36:34.166421+00:00
-- url     : https://prove2.me/theorems/a131cb96-aa11-5b76-8b42-5ec30aa22e2f
-- title:
--   Smo: kill P
-- statement:
--   The Smo construction uses the kill P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SmoothRepresentationsGL/ChartSmul.lean#L29-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SmoothRepresentationsGL/ChartSmul.lean#L29-L75

import Mathlib
import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb
import Definitions.hex_16.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ChartSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (whittaker)
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin pLoc sFin sLoc)
open UpperTheory.V UpperTheory.V.Af.Smo
open UpperTheory.V.TR (Rinf Lie chart infGL pInf sInf toL lmul oneL invSet CuspSub)
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff Topology

theorem UpperTheory.V.Af.Smo.killP :
    UpperTheory.V.Af.Smo.ArchKir → UpperTheory.V.Af.Smo.FinKir → UpperTheory.V.Af.Smo.EmbY → UpperTheory.V.Af.Smo.PsiInf → UpperTheory.V.Af.Smo.ChartCont → UpperTheory.V.Af.Smo.KillP := by sorry
