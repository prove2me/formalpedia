-- Prove2me | Theorems.hex_c9.hex_19.Thm_P2M_Formalism_IndefR_CxPass_PassRep_key_row__a4e58f0556a6
-- name    : P2M_Formalism_IndefR_CxPass_PassRep_key_row__a4e58f0556a6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:41:04.016268+00:00
-- url     : https://prove2.me/theorems/c919ce13-5d78-5308-ab92-ae708b0ed01b
-- title:
--   P2 M Formalism Indef R Cx Pass Pass Rep key row  a4e58f0556a6: P2 M Formalism Indef R Cx Pass Pass Rep key row  a4e58f0556a6
-- statement:
--   The P2 M Formalism Indef R Cx Pass Pass Rep key row  a4e58f0556a6 construction uses the P2 M Formalism Indef R Cx Pass Pass Rep key row  a4e58f0556a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassRep.lean#L171-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassRep.lean#L171-L178

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.PassRep
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem P2M_Formalism_IndefR_CxPass_PassRep_key_row__a4e58f0556a6 {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc)
    (b : Bool) (hr : ∀ t, LinearMap.range (X.iC cr b t) = LinearMap.range (X.iC cr b Bs.μ0)) (hq : X.RATmu cr b)
    (t : Bs.Tup) (x : Fin ((lv (fc X.zs) b).dQ t) → K) :
    X.iC cr b Bs.μ0 (cpt Bs.v0.embedding ((X.rowMat cr b t).mulVec x)) = X.iC cr b t (cpt Bs.v0.embedding x) := by sorry

alias «Formalism».«IndefR».«CxPass».«PassRep».«key_row'» := P2M_Formalism_IndefR_CxPass_PassRep_key_row__a4e58f0556a6
