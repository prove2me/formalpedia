-- Prove2me | Theorems.hex_7b.hex_4d.Thm_LateralTheory_E_Deg0Pf_rR_comp
-- name    : LateralTheory.E.Deg0Pf.rR_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:03:49.669597+00:00
-- url     : https://prove2.me/theorems/7b4d5aa9-c70c-4f04-a0bb-28d91d864ab6
-- title:
--   Deg0 Pf: r R comp
-- statement:
--   The Deg0 Pf construction uses the r R comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PrimMapComp.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PrimMapComp.lean#L27-L29

import Definitions.hex_00.hex_ec.Def_Development_EtaleCohomology_EtaleSheaves_AcycQAPf
import Definitions.hex_82.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_PrimMapComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.AcycQAPf
open LateralTheory LateralTheory.E LateralTheory.E.Deg0Pf

theorem LateralTheory.E.Deg0Pf.rR_comp {S : Type} [CommRing S] (f g : S) :
    (rR f g).comp (algebraMap S (Localization.Away g)) = algebraMap S (Localization.Away (f * g)) := by sorry
