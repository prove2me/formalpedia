-- Prove2me | Theorems.hex_97.hex_4b.Thm_GlobalTheory_ShapeNeg_levRep_val
-- name    : GlobalTheory.ShapeNeg.levRep_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:44:08.654632+00:00
-- url     : https://prove2.me/theorems/974baf12-ebc7-4974-a4e3-a985bf1a158e
-- title:
--   Shape Neg: lev Rep val
-- statement:
--   The Shape Neg construction uses the lev Rep val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevRepZApply.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevRepZApply.lean#L51-L52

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

theorem GlobalTheory.ShapeNeg.levRep_val (ρ : Representation O G M) (c : O) (g : G) (x : Lev M c) :
    (levRep ρ c g x).val = ρ g x.val := by sorry
