-- Prove2me | Theorems.hex_aa.hex_f1.Thm_LateralTheory_E_LeafGlueProperPf_irr_union
-- name    : LateralTheory.E.LeafGlueProperPf.irr_union
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:13:29.988226+00:00
-- url     : https://prove2.me/theorems/aaf18f5d-6507-5b71-91a9-147a6f95bc28
-- title:
--   Leaf Glue Proper Pf: irr union
-- statement:
--   The Leaf Glue Proper Pf construction uses the irr union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueProperPf.lean#L100-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueProperPf.lean#L100-L110

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueProperPf

theorem LateralTheory.E.LeafGlueProperPf.irr_union {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsIrreducible U) (hV : IsIrreducible V)
    (hVo : IsOpen U) (hi : (U ∩ V).Nonempty) (hc : U ∪ V = Set.univ) : IrreducibleSpace X := by sorry
