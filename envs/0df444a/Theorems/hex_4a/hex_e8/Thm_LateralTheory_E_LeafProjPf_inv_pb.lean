-- Prove2me | Theorems.hex_4a.hex_e8.Thm_LateralTheory_E_LeafProjPf_inv_pb
-- name    : LateralTheory.E.LeafProjPf.inv_pb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:29:25.453286+00:00
-- url     : https://prove2.me/theorems/4ae89a69-5893-598d-b13b-92c8c1ba2e3e
-- title:
--   Leaf Proj Pf: inv pb
-- statement:
--   The Leaf Proj Pf construction uses the inv pb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjPf.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjPf.lean#L22-L23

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

theorem LateralTheory.E.LeafProjPf.inv_pb (q : ℕ) {E : Spc} {P : Spc} (g : P ⟶ E) (hE : Inv q E) : Inv q P := by sorry
