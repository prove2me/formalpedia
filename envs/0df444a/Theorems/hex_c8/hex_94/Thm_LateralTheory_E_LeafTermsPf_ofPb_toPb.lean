-- Prove2me | Theorems.hex_c8.hex_94.Thm_LateralTheory_E_LeafTermsPf_ofPb_toPb
-- name    : LateralTheory.E.LeafTermsPf.ofPb_toPb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:40.054312+00:00
-- url     : https://prove2.me/theorems/c89473bf-5779-5117-9bf6-c437c637b13c
-- title:
--   Leaf Terms Pf: of Pb to Pb
-- statement:
--   The Leaf Terms Pf construction uses the of Pb to Pb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTermsPf.lean#L85-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTermsPf.lean#L85-L96

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_29.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_LeafTermsPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTermsPf
variable {R : Type} [CommRing R]
variable {Y X : Scheme.{0}} (f : Y ⟶ X)

theorem LateralTheory.E.LeafTermsPf.ofPb_toPb (n : ℕ) : ofPb f n ≫ toPb f n = 𝟙 _ := by sorry
