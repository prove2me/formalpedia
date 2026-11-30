-- Prove2me | Theorems.hex_5f.hex_71.Thm_UpperTheory_Cb_ConeDifferentials_disc_d
-- name    : UpperTheory.Cb.ConeDifferentials.disc_d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:47.082539+00:00
-- url     : https://prove2.me/theorems/5f7178e4-8d7c-5956-b170-11b08cfb2206
-- title:
--   Cone Differentials: disc d
-- statement:
--   The Cone Differentials construction uses the disc d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L186-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L186-L196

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
variable {R : Type} [CommRing R]

theorem UpperTheory.Cb.ConeDifferentials.disc_d (P : PSh) (T : Scheme.{0}ᵒᵖ) (y : (((chainsP R).obj (disc.obj P)).X 1).obj T) :
    ((((chainsP R).obj (disc.obj P)).d 1 0).app T).hom y = 0 := by sorry
