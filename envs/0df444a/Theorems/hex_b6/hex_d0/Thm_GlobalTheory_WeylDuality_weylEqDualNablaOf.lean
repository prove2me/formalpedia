-- Prove2me | Theorems.hex_b6.hex_d0.Thm_GlobalTheory_WeylDuality_weylEqDualNablaOf
-- name    : GlobalTheory.WeylDuality.weylEqDualNablaOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T21:55:53.825714+00:00
-- url     : https://prove2.me/theorems/b6d04ed3-fdf2-41ea-914d-fda484dcba27
-- title:
--   Weyl Duality: weyl Eq Dual Nabla Of
-- statement:
--   The Weyl Duality construction uses the weyl Eq Dual Nabla Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApplyWordMemDualWeyl.lean#L301-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApplyWordMemDualWeyl.lean#L301-L321

import Mathlib
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_d2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyWordMemDualWeyl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
noncomputable section
open GlobalTheory GlobalTheory.WeylDuality

theorem GlobalTheory.WeylDuality.weylEqDualNablaOf : WeylEqDualNablaOf := by sorry
