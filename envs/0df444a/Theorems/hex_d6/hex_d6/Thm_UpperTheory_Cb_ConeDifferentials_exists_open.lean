-- Prove2me | Theorems.hex_d6.hex_d6.Thm_UpperTheory_Cb_ConeDifferentials_exists_open
-- name    : UpperTheory.Cb.ConeDifferentials.exists_open
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:59:40.247778+00:00
-- url     : https://prove2.me/theorems/d6d67946-e3bf-47aa-83b5-20d70c43df77
-- title:
--   Cone Differentials: exists open
-- statement:
--   The Cone Differentials construction uses the exists open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L277-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L277-L285

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]

theorem UpperTheory.Cb.ConeDifferentials.exists_open {T : Scheme.{0}} (t : T) {Y : Type} (F : Finset Y) (O : Y → T.Opens) (h : ∀ p ∈ F, t ∈ O p) :
    ∃ V : T.Opens, t ∈ V ∧ ∀ p ∈ F, V ≤ O p := by sorry
