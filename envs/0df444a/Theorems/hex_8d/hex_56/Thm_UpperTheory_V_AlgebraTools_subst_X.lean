-- Prove2me | Theorems.hex_8d.hex_56.Thm_UpperTheory_V_AlgebraTools_subst_X
-- name    : UpperTheory.V.AlgebraTools.subst_X
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:15:23.087806+00:00
-- url     : https://prove2.me/theorems/8d564f74-e42d-493f-af03-e141232e2d98
-- title:
--   Algebra Tools: subst X
-- statement:
--   The Algebra Tools construction uses the subst X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/InducedAutomorphicForms/IsIrreducibleIff.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/InducedAutomorphicForms/IsIrreducibleIff.lean#L59-L61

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

theorem UpperTheory.V.AlgebraTools.subst_X {k n : Type} [CommRing k] [Fintype n] (A : Matrix n n k) (i : n) :
    subst A (MvPolynomial.X i) = ∑ j, A j i • MvPolynomial.X j := by sorry
