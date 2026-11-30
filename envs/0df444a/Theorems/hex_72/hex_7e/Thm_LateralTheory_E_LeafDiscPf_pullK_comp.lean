-- Prove2me | Theorems.hex_72.hex_7e.Thm_LateralTheory_E_LeafDiscPf_pullK_comp
-- name    : LateralTheory.E.LeafDiscPf.pullK_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:08:59.274838+00:00
-- url     : https://prove2.me/theorems/727e887c-3246-45cf-9ddf-8f0fcb8b5f3e
-- title:
--   Leaf Disc Pf: pull K comp
-- statement:
--   The Leaf Disc Pf construction uses the pull K comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDiscPf.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDiscPf.lean#L8-L12

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_b8.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_LeafDiscPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC HomologicalComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafDiscPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.LeafDiscPf.pullK_comp {K L M : Cx R} (f : K ⟶ L) (g : L ⟶ M) (F : Shv R) (n : ℤ) (x : HK R M F n) :
    HK.pull R (f ≫ g) F n x = HK.pull R f F n (HK.pull R g F n x) := by sorry
