-- Prove2me | Theorems.hex_68.hex_c2.Thm_UpperTheory_V_AlgebraTools_Cx_B_le_Z
-- name    : UpperTheory.V.AlgebraTools.Cx.B_le_Z
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:28:23.700087+00:00
-- url     : https://prove2.me/theorems/68c2221c-30fc-4962-81fd-8f78db8a8f28
-- title:
--   Cx: B le Z
-- statement:
--   The Cx construction uses the B le Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ContinuousContractNth.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ContinuousContractNth.lean#L26-L29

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

theorem UpperTheory.V.AlgebraTools.Cx.B_le_Z (K : Cx A) (n : ℕ) : K.B n ≤ K.Z n := by sorry
