-- Prove2me | Theorems.hex_c9.hex_fc.Thm_P2M_UpperTheory_Cb_ConeDifferentials_ch___obj_21ba5e452abf
-- name    : P2M_UpperTheory_Cb_ConeDifferentials_ch___obj_21ba5e452abf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:58:56.514779+00:00
-- url     : https://prove2.me/theorems/c9fcf015-3fa8-529c-9985-329e271543c3
-- title:
--   P2 M Upper Theory Cb Cone Differentials ch   obj 21ba5e452abf: P2 M Upper Theory Cb Cone Differentials ch   obj 21ba5e452abf
-- statement:
--   The P2 M Upper Theory Cb Cone Differentials ch   obj 21ba5e452abf construction uses the P2 M Upper Theory Cb Cone Differentials ch   obj 21ba5e452abf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L45-L46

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
variable {J : Type} [Preorder J] (Z : J ⥤ PSh)

theorem P2M_UpperTheory_Cb_ConeDifferentials_ch___obj_21ba5e452abf {n : ℕ} {T : Scheme.{0}ᵒᵖ} (x : Sx (hoc Z) (n+1) T) (i : Fin (n+2)) (k : Fin (n+1)) :
    (ch Z (((hoc Z).δ i).app T x)).obj k = (ch Z x).obj (i.succAbove k) := by sorry

alias «UpperTheory».«Cb».«ConeDifferentials».«ch_δ_obj» := P2M_UpperTheory_Cb_ConeDifferentials_ch___obj_21ba5e452abf
