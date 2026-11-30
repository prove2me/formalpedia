-- Prove2me | Theorems.hex_8d.hex_ee.Thm_GlobalTheory_ShapeNeg_levRepZ_apply
-- name    : GlobalTheory.ShapeNeg.levRepZ_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:46:30.102174+00:00
-- url     : https://prove2.me/theorems/8dee0a60-b08a-45c4-a69a-164305537f6f
-- title:
--   Shape Neg: lev Rep Z apply
-- statement:
--   The Shape Neg construction uses the lev Rep Z apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevRepZApply.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevRepZApply.lean#L72-L74

import Mathlib
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShapeNeg
variable {O : Type} [CommRing O] (M : Type) [AddCommGroup M] [Module O M]
variable {M}
variable {G : Type} [Group G]

theorem GlobalTheory.ShapeNeg.levRepZ_apply (p r : ℕ) [NeZero (p ^ r)] {c : O} (h : ((p : O) ^ r) ∈ Ideal.span {c})
    (ρ : Representation O G M) (g : G) (x : Lev M c) :
    levRepZ p r h ρ g x = levRep ρ c g x := by sorry
