-- Prove2me | Theorems.hex_a2.hex_63.Thm_UpperTheory_V_AlgebraTools_Cx_cls_eq_zero
-- name    : UpperTheory.V.AlgebraTools.Cx.cls_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:23.311948+00:00
-- url     : https://prove2.me/theorems/a26367d2-48e3-41d2-bd0c-c6ea6c224fa0
-- title:
--   Cx: cls eq zero
-- statement:
--   The Cx construction uses the cls eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ContinuousContractNth.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ContinuousContractNth.lean#L35-L36

import Mathlib
import Definitions.hex_b9.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ContinuousContractNth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
attribute [instance] Cx.grp Cx.mod
open UpperTheory.V.AlgebraTools.Cx
variable {A : Type} [CommRing A]

theorem UpperTheory.V.AlgebraTools.Cx.cls_eq_zero (K : Cx A) {n : ℕ} (z : K.Z n) : K.cls z = 0 ↔ z.1 ∈ K.B n := by sorry
