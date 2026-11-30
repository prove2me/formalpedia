-- Prove2me | Theorems.hex_79.hex_28.Thm_GlobalTheory_GroupAlg_ClassSum_classSum_comm
-- name    : GlobalTheory.GroupAlg.ClassSum.classSum_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:52:37.742482+00:00
-- url     : https://prove2.me/theorems/7928bfb4-2159-5ca5-8b92-3cb3fe3494a1
-- title:
--   Class Sum: class Sum comm
-- statement:
--   The Class Sum construction uses the class Sum comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CenterMonoidAlgebraLeSpanCentralIntegral.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CenterMonoidAlgebraLeSpanCentralIntegral.lean#L17-L30

import Mathlib
import Definitions.hex_7c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CenterMonoidAlgebraLeSpanCentralIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.GroupAlg GlobalTheory.GroupAlg.ClassSum
open MonoidAlgebra
variable {G : Type} [Group G] [Fintype G]

theorem GlobalTheory.GroupAlg.ClassSum.classSum_comm [DecidableEq (ConjClasses G)] (C : ConjClasses G) (a : MonoidAlgebra ℤ G) :
    classSum C * a = a * classSum C := by sorry
