-- Prove2me | Theorems.hex_61.hex_f6.Thm_LateralTheory_E_LeafExtTensPf_res_injective
-- name    : LateralTheory.E.LeafExtTensPf.res_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:55:12.816255+00:00
-- url     : https://prove2.me/theorems/61f6c1fb-0de7-54bf-b083-50ab4183962c
-- title:
--   Leaf Ext Tens Pf: res injective
-- statement:
--   The Leaf Ext Tens Pf construction uses the res injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExtTensPf.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExtTensPf.lean#L11-L18

import Definitions.hex_1d.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_PairExtensionOfTensorUniversal
import Definitions.hex_b6.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtTensPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExtTensPf

theorem LateralTheory.E.LeafExtTensPf.res_injective (R : Type) [CommRing R] (F : Shv R) (n : ℤ) : Injective ((res R F).X n) := by sorry
