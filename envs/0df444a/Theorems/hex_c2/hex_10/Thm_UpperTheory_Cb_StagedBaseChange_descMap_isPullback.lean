-- Prove2me | Theorems.hex_c2.hex_10.Thm_UpperTheory_Cb_StagedBaseChange_descMap_isPullback
-- name    : UpperTheory.Cb.StagedBaseChange.descMap_isPullback
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:30:57.359564+00:00
-- url     : https://prove2.me/theorems/c210f6d5-ec2d-5f1a-8339-80c94f0ff3e3
-- title:
--   Staged Base Change: desc Map is Pullback
-- statement:
--   The Staged Base Change construction uses the desc Map is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/IsOpenImmersionInclusionOfPiecewise.lean#L144-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/IsOpenImmersionInclusionOfPiecewise.lean#L144-L151

import Mathlib
import Definitions.hex_5d.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclPiecePf
import Definitions.hex_92.hex_6c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitOfCofilteredAffineBaseChangeSquares
import Definitions.hex_28.hex_f5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitCompactOfCofilteredCartesianAffineTransitio
import Definitions.hex_50.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsOpenImmersionInclusionOfPiecewise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf LateralTheory.E.LeafInclDescendPf LateralTheory.E.LeafInclPiecePf
open UpperTheory UpperTheory.Cb UpperTheory.Cb.StagedBaseChange
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
variable {R R1 : Subalgebra k Ω} (h1 : R ≤ R1) {DU DW : Scheme.{0}} (qU : DU ⟶ Sp R) (qW : DW ⟶ Sp R)
  (ψ : pullback qW (incl h1) ⟶ pullback qU (incl h1))
  (hψ : ψ ≫ pullback.snd qU (incl h1) = pullback.snd qW (incl h1))

theorem UpperTheory.Cb.StagedBaseChange.descMap_isPullback {A B : Subalgebra k Ω} (hA : R ≤ A) (hB : R ≤ B) (h1A : R1 ≤ A) (h1B : R1 ≤ B)
    (hAB : A ≤ B) :
    IsPullback (lvl hA hB hAB qW) (descMap h1 hB h1B qU qW ψ hψ) (descMap h1 hA h1A qU qW ψ hψ)
      (lvl hA hB hAB qU) := by sorry
