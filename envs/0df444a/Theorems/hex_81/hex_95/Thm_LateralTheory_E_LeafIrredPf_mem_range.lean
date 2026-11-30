-- Prove2me | Theorems.hex_81.hex_95.Thm_LateralTheory_E_LeafIrredPf_mem_range
-- name    : LateralTheory.E.LeafIrredPf.mem_range
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:51:36.327804+00:00
-- url     : https://prove2.me/theorems/8195e01d-57a3-53e9-8e0e-dc22c091a536
-- title:
--   Leaf Irred Pf: mem range
-- statement:
--   The Leaf Irred Pf construction uses the mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafIrredPf.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafIrredPf.lean#L8-L13

import Definitions.hex_23.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendVCut
import Definitions.hex_8d.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_LeafIrredPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
open LateralTheory LateralTheory.E LateralTheory.E.LeafIrredPf

theorem LateralTheory.E.LeafIrredPf.mem_range {C0 D0 S T : Scheme.{0}} {v0 : C0 ⟶ D0} {c0 : C0 ⟶ T} {q : D0 ⟶ S} {t : T ⟶ S}
    (h : IsPullback v0 c0 q t) (x : D0) (y : T) (hxy : q x = t y) : x ∈ Set.range v0 := by sorry
