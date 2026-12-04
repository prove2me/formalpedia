-- Prove2me | Theorems.hex_74.hex_6a.Thm_Formalism_IndefR_Cx_okOp_opAll
-- name    : Formalism.IndefR.Cx.okOp_opAll
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:34:22.791081+00:00
-- url     : https://prove2.me/theorems/746a3305-9293-5950-b07f-5f3264f8e058
-- title:
--   Cx: ok Op op All
-- statement:
--   The Cx construction uses the ok Op op All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MajAtEqZeroOfMemQpOfNe.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MajAtEqZeroOfMemQpOfNe.lean#L18-L35

import Mathlib
import Definitions.hex_ef.hex_89.Def_Formalism_LocalToGlobal_IndefiniteReal_EquivFunOM
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_3b.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_MajAtEqZeroOfMemQpOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx.GroupActionMatrices
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty : Type}

theorem Formalism.IndefR.Cx.okOp_opAll {B : BlockDat K G Pl0} {D : InertDat3 B I0 Ty} {s : ℕ} (h : B.Ok s) (hD : D.Ok3) (hH : B.OkH)
    (hH3 : D.InertRationalAdjoint) : OkOp B D.opAll := by sorry
