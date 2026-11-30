-- Prove2me | Theorems.hex_be.hex_63.Thm_LateralTheory_E_ContIndPf_affine_preimage
-- name    : LateralTheory.E.ContIndPf.affine_preimage
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:53:46.140343+00:00
-- url     : https://prove2.me/theorems/be630b1a-4805-5d23-916f-0e4d255e60f4
-- title:
--   Cont Ind Pf: affine preimage
-- statement:
--   The Cont Ind Pf construction uses the affine preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContIndPf.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContIndPf.lean#L74-L77

import Definitions.hex_95.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_ContPf
import Definitions.hex_b1.hex_38.Def_Development_EtaleCohomology_EtaleSheaves_ContIndPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.ContIndPf
variable {X : Scheme.{0}}

theorem LateralTheory.E.ContIndPf.affine_preimage (W : X.Opens) {B : X.Opens} (h : B ≤ W) (hB : IsAffineOpen B) :
    IsAffineOpen (W.ι ⁻¹ᵁ B) := by sorry
