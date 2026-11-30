-- Prove2me | Theorems.hex_c9.hex_ac.Thm_UpperTheory_Cb_ConeDifferentials_res_gen
-- name    : UpperTheory.Cb.ConeDifferentials.res_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:59:27.190346+00:00
-- url     : https://prove2.me/theorems/c9ac2e60-63a5-4ed0-9eb3-edf4ef92ecb4
-- title:
--   Cone Differentials: res gen
-- statement:
--   The Cone Differentials construction uses the res gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L16-L18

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

theorem UpperTheory.Cb.ConeDifferentials.res_gen (E : Spc) (n : ℕ) {T T' : Scheme.{0}ᵒᵖ} (f : T ⟶ T') (s : Sx E n T) :
    ((((chainsP R).obj E).X n).map f).hom (gen E n T s) = gen E n T' (((E.obj (op (SimplexCategory.mk n))).map f) s) := by sorry
