-- Prove2me | Theorems.hex_c9.hex_28.Thm_Formalism_L2_Indef_IndefPkg2_tuple_is_base_or_member
-- name    : Formalism.L2.Indef.IndefPkg2.tuple_is_base_or_member
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T11:47:02.162904+00:00
-- url     : https://prove2.me/theorems/c9282817-f760-54ed-9496-1c7b504bb15c
-- title:
--   Indef Pkg2: tuple is base or member
-- statement:
--   The Indef Pkg2 construction uses the tuple is base or member property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/PairingConditionOfInverseMatrixIdentity.lean#L152-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/PairingConditionOfInverseMatrixIdentity.lean#L152-L156

import Mathlib
import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_PairingConditionOfInverseMatrixIdentity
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
open Formalism Formalism.L2 Formalism.L2.Indef
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Indef.IndefPkg2
variable {Bs : DefBase K} {A : DefAmb Bs} {fc : DefSub A → DefFace Bs} {cf : ConvFace Bs} {C CH : ℝ}
  (P : IndefPkg2 A fc cf C CH)

theorem Formalism.L2.Indef.IndefPkg2.tuple_is_base_or_member : ∀ t : Bs.Tup, t = Bs.μ0 ∨ ∃ w, P.core.cols.μ w = t := by sorry
