-- Prove2me | Theorems.hex_67.hex_7f.Thm_UpperTheory_V_GradeZeroInterpolatingElement_wt_rev
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.wt_rev
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:18.770092+00:00
-- url     : https://prove2.me/theorems/677f1eb9-4b9f-4609-b6d0-b2e0d930960d
-- title:
--   Grade Zero Interpolating Element: wt rev
-- statement:
--   The Grade Zero Interpolating Element construction uses the wt rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/MapRepApply.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/MapRepApply.lean#L30-L30

import Mathlib
import Definitions.hex_26.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_MapRepApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.GradeZeroInterpolatingElement.wt_rev (i j : Fin 4) : wt j.rev i.rev = wt i j := by sorry
