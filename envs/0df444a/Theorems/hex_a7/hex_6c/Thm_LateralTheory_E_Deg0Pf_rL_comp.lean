-- Prove2me | Theorems.hex_a7.hex_6c.Thm_LateralTheory_E_Deg0Pf_rL_comp
-- name    : LateralTheory.E.Deg0Pf.rL_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:03:03.363699+00:00
-- url     : https://prove2.me/theorems/a76cfd72-8fe4-5587-bafd-96856f0f9d80
-- title:
--   Deg0 Pf: r L comp
-- statement:
--   The Deg0 Pf construction uses the r L comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PrimMapComp.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PrimMapComp.lean#L23-L25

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

theorem LateralTheory.E.Deg0Pf.rL_comp {S : Type} [CommRing S] (f g : S) :
    (rL f g).comp (algebraMap S (Localization.Away f)) = algebraMap S (Localization.Away (f * g)) := by sorry
