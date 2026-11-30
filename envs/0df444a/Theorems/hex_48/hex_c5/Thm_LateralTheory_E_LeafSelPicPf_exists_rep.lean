-- Prove2me | Theorems.hex_48.hex_c5.Thm_LateralTheory_E_LeafSelPicPf_exists_rep
-- name    : LateralTheory.E.LeafSelPicPf.exists_rep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:20.548639+00:00
-- url     : https://prove2.me/theorems/48c58cee-79f0-51cf-a365-73d9b99918ea
-- title:
--   Leaf Sel Pic Pf: exists rep
-- statement:
--   The Leaf Sel Pic Pf construction uses the exists rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSelPicPf.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSelPicPf.lean#L23-L33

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

theorem LateralTheory.E.LeafSelPicPf.exists_rep {B : Type} [CommRing B] [IsDedekindDomain B] (q : ℕ) (c : ClassGroup B) (hc : c ^ q = 1) :
    ∃ (I : (FractionalIdeal B⁰ (FractionRing B))ˣ) (f : (FractionRing B)ˣ),
      ClassGroup.mk (FractionRing B) I = c ∧ toPrincipalIdeal B (FractionRing B) f = I ^ q := by sorry
