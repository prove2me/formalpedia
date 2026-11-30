-- Prove2me | Theorems.hex_c3.hex_1f.Thm_UpperTheory_Cb_ConeDifferentials_d_gen
-- name    : UpperTheory.Cb.ConeDifferentials.d_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:58:47.690528+00:00
-- url     : https://prove2.me/theorems/c31fb1d4-6d7a-5880-9f83-d3b60ed622ef
-- title:
--   Cone Differentials: d gen
-- statement:
--   The Cone Differentials construction uses the d gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L24-L37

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

theorem UpperTheory.Cb.ConeDifferentials.d_gen (E : Spc) (n : ℕ) (T : Scheme.{0}ᵒᵖ) (s : Sx E (n+1) T) :
    (((((chainsP R).obj E).d (n+1) n).app T).hom (gen E (n+1) T s)) =
      ∑ i : Fin (n+2), ((-1 : ℤ)^(i:ℕ)) • gen E n T (((E.δ i).app T) s) := by sorry
