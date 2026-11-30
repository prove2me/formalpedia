-- Prove2me | Theorems.hex_c6.hex_1c.Thm_UpperTheory_V_AlgebraTools_matRep_apply
-- name    : UpperTheory.V.AlgebraTools.matRep_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:38:58.864821+00:00
-- url     : https://prove2.me/theorems/c61c72c8-f7e6-475b-aa81-5fa95c3de81c
-- title:
--   Algebra Tools: mat Rep apply
-- statement:
--   The Algebra Tools construction uses the mat Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/InducedAutomorphicForms/IsIrreducibleIff.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/InducedAutomorphicForms/IsIrreducibleIff.lean#L50-L52

import Mathlib
import Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InducedAutomorphicForms_IsIrreducibleIff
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
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]

theorem UpperTheory.V.AlgebraTools.matRep_apply {n : Type} [Fintype n] [DecidableEq n] (r : G →* GL n k) (g : G) (v : n → k) :
    matRep r g v = (r g : Matrix n n k).mulVec v := by sorry
