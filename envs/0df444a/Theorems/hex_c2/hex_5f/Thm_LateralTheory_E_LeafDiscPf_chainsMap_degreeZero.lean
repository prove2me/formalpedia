-- Prove2me | Theorems.hex_c2.hex_5f.Thm_LateralTheory_E_LeafDiscPf_chainsMap_degreeZero
-- name    : LateralTheory.E.LeafDiscPf.chainsMap_degreeZero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:08:54.188131+00:00
-- url     : https://prove2.me/theorems/c25fde29-6c4b-564f-b2b9-b6479f8773c8
-- title:
--   Leaf Disc Pf: chains Map degree Zero
-- statement:
--   The Leaf Disc Pf construction uses the chains Map degree Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDiscPf.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDiscPf.lean#L25-L27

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

theorem LateralTheory.E.LeafDiscPf.chainsMap_degreeZero {E E' : Spc} (h : E ⟶ E') : ((chains R).map h).f 0 =
    (chainsXIso R E 0).hom ≫ (free R).map (h.app (op (SimplexCategory.mk 0))) ≫ (chainsXIso R E' 0).inv := by sorry
