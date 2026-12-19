-- Prove2me | Theorems.hex_b5.hex_7f.Thm_UpperTheory_V_Af_Smo_innerZero
-- name    : UpperTheory.V.Af.Smo.innerZero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:38:50.814803+00:00
-- url     : https://prove2.me/theorems/b57f1d95-a76f-560f-a7a7-e359bfc6b632
-- title:
--   Smo: inner Zero
-- statement:
--   The Smo construction uses the inner Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SmoothRepresentationsGL/InnerZero.lean#L101-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SmoothRepresentationsGL/InnerZero.lean#L101-L112

import Mathlib
import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Definitions.hex_13.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_InnerZero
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

theorem UpperTheory.V.Af.Smo.innerZero :
    UpperTheory.V.Af.Smo.InnerZero := by sorry
