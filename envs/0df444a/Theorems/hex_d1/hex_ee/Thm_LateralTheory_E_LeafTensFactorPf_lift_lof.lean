-- Prove2me | Theorems.hex_d1.hex_ee.Thm_LateralTheory_E_LeafTensFactorPf_lift_lof
-- name    : LateralTheory.E.LeafTensFactorPf.lift_lof
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:44:07.37689+00:00
-- url     : https://prove2.me/theorems/d1ee61d0-444d-5f53-87cd-f24ee6bb989d
-- title:
--   Leaf Tens Factor Pf: lift lof
-- statement:
--   The Leaf Tens Factor Pf construction uses the lift lof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensFactorPf.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensFactorPf.lean#L10-L16

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_ba.hex_13.Def_Development_EtaleCohomology_TateTwists_EtaleTensorHomDescendsAlongTensorPairing
import Definitions.hex_1e.hex_4d.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensFactorPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.E LateralTheory.E.LeafTensFactorPf

theorem LateralTheory.E.LeafTensFactorPf.lift_lof {R : Type} [CommRing R] {I J T : Cx R} (τ : Pair I J T) (U : Scheme.{0}) (s t w : ℤ) (hw : s + t = w)
    (a : Sec (I.X s) U) (b : Sec (J.X t) U) :
    τ.lift U w (DirectSum.of (fun p : {p : ℤ × ℤ // p.1 + p.2 = w} => Sec (I.X p.1.1) U ⊗[ULift.{1} R] Sec (J.X p.1.2) U)
      ⟨(s, t), hw⟩ (a ⊗ₜ b)) = τ.mul U s t w hw a b := by sorry
