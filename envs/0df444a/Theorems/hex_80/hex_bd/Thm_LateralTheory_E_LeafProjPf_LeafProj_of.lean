-- Prove2me | Theorems.hex_80.hex_bd.Thm_LateralTheory_E_LeafProjPf_LeafProj_of
-- name    : LateralTheory.E.LeafProjPf.LeafProj_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:36.869113+00:00
-- url     : https://prove2.me/theorems/80bd09ce-dcbf-5a2f-b59d-a9b86e7d3e02
-- title:
--   Leaf Proj Pf: Leaf Proj of
-- statement:
--   The Leaf Proj Pf construction uses the Leaf Proj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjPf.lean#L30-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjPf.lean#L30-L77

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

theorem LateralTheory.E.LeafProjPf.LeafProj_of (hNat : LateralTheory.E.t_E6Cut.LeafNat) : LateralTheory.E.t_E6Cut.LeafProj := by sorry
