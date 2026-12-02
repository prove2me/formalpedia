-- Prove2me | Theorems.hex_4f.hex_7b.Thm_LateralTheory_EWeil_LerayCut_enat_lt_add_of_sub_lt
-- name    : LateralTheory.EWeil.LerayCut.enat_lt_add_of_sub_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:30.258814+00:00
-- url     : https://prove2.me/theorems/4f7bff85-eed8-5e5b-9ffb-006defa1216d
-- title:
--   Leray Cut: enat lt add of sub lt
-- statement:
--   The Leray Cut construction uses the enat lt add of sub lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/LerayCut.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/LerayCut.lean#L40-L45

import Definitions.hex_4a.hex_78.Def_Development_EtaleCohomology_WeilConjectures_ArtinCut
import Definitions.hex_05.hex_b1.Def_Development_EtaleCohomology_WeilConjectures_LerayCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.E.t_E3Cut (Et IE SHExists IEComp pC)
open LateralTheory.EWeil.ArtinCut
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.LerayCut
universe u v w

theorem LateralTheory.EWeil.LerayCut.enat_lt_add_of_sub_lt (d m : ℕ) (x : ℕ∞) (hm : m ≤ d) (h : ((d - m : ℕ) : ℕ∞) < x) : (d : ℕ∞) < (m : ℕ∞) + x := by sorry
