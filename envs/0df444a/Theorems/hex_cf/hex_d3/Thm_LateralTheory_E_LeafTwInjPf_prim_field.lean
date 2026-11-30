-- Prove2me | Theorems.hex_cf.hex_d3.Thm_LateralTheory_E_LeafTwInjPf_prim_field
-- name    : LateralTheory.E.LeafTwInjPf.prim_field
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:44:21.660548+00:00
-- url     : https://prove2.me/theorems/cfd357c8-ae8a-5291-9895-1e519f0c2545
-- title:
--   Leaf Tw Inj Pf: prim field
-- statement:
--   The Leaf Tw Inj Pf construction uses the prim field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwInjPf.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwInjPf.lean#L8-L17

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

theorem LateralTheory.E.LeafTwInjPf.prim_field {q : ℕ} [NeZero q] {A : Type} [CommRing A] {K : Type} [Field K] (π : A →+* K)
    (ξ : Prim q A) : IsPrimitiveRoot (π ξ.1) q := by sorry
