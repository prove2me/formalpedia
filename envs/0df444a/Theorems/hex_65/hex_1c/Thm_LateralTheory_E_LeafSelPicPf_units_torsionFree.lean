-- Prove2me | Theorems.hex_65.hex_1c.Thm_LateralTheory_E_LeafSelPicPf_units_torsionFree
-- name    : LateralTheory.E.LeafSelPicPf.units_torsionFree
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:21.432133+00:00
-- url     : https://prove2.me/theorems/651c0f08-673a-53fe-a017-da98f61940a4
-- title:
--   Leaf Sel Pic Pf: units torsion Free
-- statement:
--   The Leaf Sel Pic Pf construction uses the units torsion Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSelPicPf.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSelPicPf.lean#L9-L21

import Definitions.hex_b0.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LeafPicCut
import Definitions.hex_1b.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_LeafSelPicPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open nonZeroDivisors IsDedekindDomain
open LateralTheory LateralTheory.E LateralTheory.E.LeafSelPicPf
open LateralTheory.E.LeafPicCut

theorem LateralTheory.E.LeafSelPicPf.units_torsionFree {B : Type} [CommRing B] [IsDedekindDomain B] {q : ℕ} (hq : q ≠ 0)
    (x : (FractionalIdeal B⁰ (FractionRing B))ˣ) (h : x ^ q = 1) : x = 1 := by sorry
