-- Prove2me | Theorems.hex_b7.hex_2e.Thm_LateralTheory_E_LeafA6suppPf_sub_map
-- name    : LateralTheory.E.LeafA6suppPf.sub_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:46:03.374251+00:00
-- url     : https://prove2.me/theorems/b72e0a73-c0f5-5e1f-bee6-26d9d6f990ba
-- title:
--   Leaf A6supp Pf: sub map
-- statement:
--   The Leaf A6supp Pf construction uses the sub map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSupport.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSupport.lean#L26-L30

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_88.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_LeafSupport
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafA6suppPf

theorem LateralTheory.E.LeafA6suppPf.sub_map {U E : Spc} (f : U ⟶ E) {N : ℕ} {Y : Scheme.{0}} (y : Sx U N Y) (j l : ℕ) (h : j + l ≤ N) :
    Sx.sub ((f.app _).app _ y) j l h = (f.app _).app _ (Sx.sub y j l h) := by sorry
