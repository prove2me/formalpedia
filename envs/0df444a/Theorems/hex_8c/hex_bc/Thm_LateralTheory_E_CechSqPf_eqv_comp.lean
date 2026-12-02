-- Prove2me | Theorems.hex_8c.hex_bc.Thm_LateralTheory_E_CechSqPf_eqv_comp
-- name    : LateralTheory.E.CechSqPf.eqv_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T15:21:02.85626+00:00
-- url     : https://prove2.me/theorems/8cbc39a4-c40b-58d2-b320-ada3768d2735
-- title:
--   Cech Sq Pf: eqv comp
-- statement:
--   The Cech Sq Pf construction uses the eqv comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechSqPf.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechSqPf.lean#L21-L25

import Definitions.hex_24.hex_df.Def_Development_EtaleCohomology_EtaleSheaves_DescIntPf
import Definitions.hex_0a.hex_96.Def_Development_EtaleCohomology_TateTwists_EtaleCechConerveImageIsoCechNerveOfPreservesWidePushouts
import Definitions.hex_b1.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_CechSqPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescIntPf
open LateralTheory LateralTheory.E LateralTheory.E.CechSqPf

theorem LateralTheory.E.CechSqPf.eqv_comp (R : Type) [CommRing R] (F : Shv R) {E E' E'' : Spc} (f : E ⟶ E') (g : E' ⟶ E'')
    (hf : Eqv R f F) (hg : Eqv R g F) : Eqv R (f ≫ g) F := by sorry
