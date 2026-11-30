-- Prove2me | Theorems.hex_b1.hex_40.Thm_LateralTheory_E_LeafConsPfA_HK_pull_comp
-- name    : LateralTheory.E.LeafConsPfA.HK_pull_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:50:50.830123+00:00
-- url     : https://prove2.me/theorems/b14014e3-48d6-51f9-922b-63b530271b57
-- title:
--   Leaf Cons Pf A: HK pull comp
-- statement:
--   The Leaf Cons Pf A construction uses the HK pull comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConsPfA.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConsPfA.lean#L12-L18

import Definitions.hex_da.hex_ad.Def_Development_EtaleCohomology_EtaleSheaves_LeafRepCut
import Definitions.hex_62.hex_4a.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafConsPfA
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut

theorem LateralTheory.E.LeafConsPfA.HK_pull_comp (R : Type) [CommRing R] {K L M : Cx R} (f : K ⟶ L) (g : L ⟶ M) (F : Shv R) (n : ℤ)
    (y : HK R M F n) : HK.pull R (f ≫ g) F n y = HK.pull R f F n (HK.pull R g F n y) := by sorry
