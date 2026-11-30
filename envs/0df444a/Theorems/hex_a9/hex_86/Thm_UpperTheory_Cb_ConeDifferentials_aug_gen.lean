-- Prove2me | Theorems.hex_a9.hex_86.Thm_UpperTheory_Cb_ConeDifferentials_aug_gen
-- name    : UpperTheory.Cb.ConeDifferentials.aug_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:58:58.627696+00:00
-- url     : https://prove2.me/theorems/a9861b69-6c64-536e-a595-aa9aaa593d22
-- title:
--   Cone Differentials: aug gen
-- statement:
--   The Cone Differentials construction uses the aug gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L20-L22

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

theorem UpperTheory.Cb.ConeDifferentials.aug_gen {E E' : Spc} (g : E ⟶ E') (n : ℕ) (T : Scheme.{0}ᵒᵖ) (s : Sx E n T) :
    ((((chainsP R).map g).f n).app T).hom (gen E n T s) = gen E' n T (((g.app _).app T) s) := by sorry
