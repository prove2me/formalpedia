-- Prove2me | Theorems.hex_98.hex_dc.Thm_PositivityTheory_TfC_FixLev_finAt_finEmb
-- name    : PositivityTheory.TfC.FixLev.finAt_finEmb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T02:05:03.860969+00:00
-- url     : https://prove2.me/theorems/98dc71ca-c7d9-5981-ba01-b0a9baa94945
-- title:
--   Fix Lev: fin At fin Emb
-- statement:
--   The Fix Lev construction uses the fin At fin Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/FixLev.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/FixLev.lean#L15-L20

import Definitions.hex_e6.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OfinProd
import Definitions.hex_f6.hex_65.Def_Development_WeilBound_CuspidalAdmissibility_FixLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.RightCosetSpace
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM UpperTheory.ConvolutionTheory.C
open scoped RestrictedProduct Classical
open PositivityTheory PositivityTheory.TfC PositivityTheory.TfC.FixLev
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem PositivityTheory.TfC.FixLev.finAt_finEmb (u : AdelicGLn.FiniteAdelicGL K n) (v : Pl K) :
    finAt v (finEmb K n u) =
      (AdelicGLn.finiteRestrictedEquiv K n u v : GL (Fin n) (v.adicCompletion K)) := by sorry
