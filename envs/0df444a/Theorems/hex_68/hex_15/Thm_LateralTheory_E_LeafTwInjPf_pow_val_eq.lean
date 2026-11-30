-- Prove2me | Theorems.hex_68.hex_15.Thm_LateralTheory_E_LeafTwInjPf_pow_val_eq
-- name    : LateralTheory.E.LeafTwInjPf.pow_val_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:44:26.517656+00:00
-- url     : https://prove2.me/theorems/6815b0ab-6d17-5124-bf49-068c4801c642
-- title:
--   Leaf Tw Inj Pf: pow val eq
-- statement:
--   The Leaf Tw Inj Pf construction uses the pow val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwInjPf.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwInjPf.lean#L19-L22

import Definitions.hex_18.hex_3d.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecPf
import Definitions.hex_76.hex_63.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.LeafTwSecPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwInjPf

theorem LateralTheory.E.LeafTwInjPf.pow_val_eq {q : ℕ} [NeZero q] {K : Type} [Field K] {μ : K} (hμ : IsPrimitiveRoot μ q) (m n : ℕ) :
    μ ^ m = μ ^ n ↔ (m : ZMod q) = n := by sorry
