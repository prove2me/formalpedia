-- Prove2me | Theorems.hex_d9.hex_2a.Thm_LateralTheory_E_LeafGlueExtendPf_dominant_of_generic
-- name    : LateralTheory.E.LeafGlueExtendPf.dominant_of_generic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:54:02.148321+00:00
-- url     : https://prove2.me/theorems/d92afc49-6b6a-5395-a883-68c10f321efe
-- title:
--   Leaf Glue Extend Pf: dominant of generic
-- statement:
--   The Leaf Glue Extend Pf construction uses the dominant of generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueExtendPf.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueExtendPf.lean#L8-L25

import Definitions.hex_87.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtendCut
import Definitions.hex_d9.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueExtendPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueExtendPf

theorem LateralTheory.E.LeafGlueExtendPf.dominant_of_generic {C W : Scheme.{0}} (e : W ⟶ C) [IsOpenImmersion e] (x : C)
    (hx : IsGenericPoint x (⊤ : Set C)) (g : Spec (C.presheaf.stalk x) ⟶ W)
    (hg : g ≫ e = C.fromSpecStalk x) : IsDominant g := by sorry
