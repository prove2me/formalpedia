-- Prove2me | Theorems.hex_c6.hex_0d.Thm_UpperTheory_V_Af_StrongMultiplicityOne_embY
-- name    : UpperTheory.V.Af.StrongMultiplicityOne.embY
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:50:17.599484+00:00
-- url     : https://prove2.me/theorems/c60d6f9b-7c52-5eec-bf8d-a35c390d22a5
-- title:
--   Strong Multiplicity One: emb Y
-- statement:
--   The Strong Multiplicity One construction uses the emb Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/StrongMultiplicityOne/CornerIsY.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/StrongMultiplicityOne/CornerIsY.lean#L30-L34

import Mathlib
import Definitions.hex_01.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_StrongMultiplicityOne_StrongMultOneC
import Definitions.hex_5a.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_StrongMultiplicityOne_CornerIsY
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
open UpperTheory.V.Af.Smo hiding psiR conv Cen SameSat ArchStep LinChange ArchKir PsiInf EmbY FinKir ChartCont ConvCont ConvFub ConvNice SeedConv EigMap KillP SphAll Vanish OrthStep OrthConv EigOfSat Seed SetUp Pair CenSame
open GlobalTheory.CuspRep (Cinf Lie chart infGL pInf sInf toL lmul invSet)
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff Topology
open UpperTheory.V UpperTheory.V.Af.StrongMultiplicityOne

theorem UpperTheory.V.Af.StrongMultiplicityOne.embY :
    UpperTheory.V.Af.StrongMultiplicityOne.EmbY := by sorry
