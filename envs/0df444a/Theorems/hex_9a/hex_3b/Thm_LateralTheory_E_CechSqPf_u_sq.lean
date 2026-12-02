-- Prove2me | Theorems.hex_9a.hex_3b.Thm_LateralTheory_E_CechSqPf_u_sq
-- name    : LateralTheory.E.CechSqPf.u_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T15:20:58.707492+00:00
-- url     : https://prove2.me/theorems/9a3bd30c-017e-5262-9dac-219085554497
-- title:
--   Cech Sq Pf: u sq
-- statement:
--   The Cech Sq Pf construction uses the u sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechSqPf.lean#L56-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechSqPf.lean#L56-L65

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

theorem LateralTheory.E.CechSqPf.u_sq {C D Y' : CommRingCat.{0}} (g : C ⟶ D) (φ' : C ⟶ Y') :
    uMap g φ' ≫ ag g = ag (pushout.inr g φ') ≫ sch.map (Spec.map φ') := by sorry
