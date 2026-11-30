-- Prove2me | Theorems.hex_8e.hex_12.Thm_LateralTheory_E_LeafProjPf_cast_zero
-- name    : LateralTheory.E.LeafProjPf.cast_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:29:23.174185+00:00
-- url     : https://prove2.me/theorems/8e129f81-9420-5ff4-87a8-038c6dd8b1b7
-- title:
--   Leaf Proj Pf: cast zero
-- statement:
--   The Leaf Proj Pf construction uses the cast zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjPf.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjPf.lean#L12-L14

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_b3.hex_eb.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafProjPf

theorem LateralTheory.E.LeafProjPf.cast_zero (q : ℕ) {E : Spc} {n i n' i' : ℤ} (hn : n = n') (hi : i = i') :
    Ht.cast hn hi (0 : Ht q E n i) = 0 := by sorry
