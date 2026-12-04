-- Prove2me | Theorems.hex_4f.hex_fb.Thm_Formalism_IndefR_Cx_CxData_heckeB_of
-- name    : Formalism.IndefR.Cx.CxData.heckeB_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T12:52:02.538867+00:00
-- url     : https://prove2.me/theorems/4ffb779e-5f51-5571-b3a9-faf95c87dde2
-- title:
--   Cx Data: hecke B of
-- statement:
--   The Cx Data construction uses the hecke B of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxHecke.lean#L186-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxHecke.lean#L186-L187

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_PairingConditionOfInverseMatrixIdentity
import Definitions.hex_39.hex_dc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxHecke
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
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
  (cf : ConvFace Bs)
variable {X cr b cf}

theorem Formalism.IndefR.Cx.CxData.heckeB_of (h2 : X.H2 cr false) (hk : X.KForm false) (he : X.EWnorm false) (hp : X.H4pos)
    (H : X.HeckeRowsC cr false cf) (HW : X.HeckeWC false cf) : Nonempty (HeckeAll cf (X.data cr false)) := by sorry
