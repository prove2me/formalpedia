-- Prove2me | Theorems.hex_4d.hex_2b.Thm_LateralTheory_E_AICAcycPf_acyc_of_iso
-- name    : LateralTheory.E.AICAcycPf.acyc_of_iso
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:47:52.164303+00:00
-- url     : https://prove2.me/theorems/4d2b93a3-09ff-5b2d-851a-b46a50a0576b
-- title:
--   AICAcyc Pf: acyc of iso
-- statement:
--   The AICAcyc Pf construction uses the acyc of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AICAcycPf.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AICAcycPf.lean#L8-L17

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_57.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_AICAcycPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.AICAcycPf

theorem LateralTheory.E.AICAcycPf.acyc_of_iso (q : ℕ) {X Y : Scheme.{0}} (e : X ≅ Y) (h : Acyc q (sch.obj Y)) : Acyc q (sch.obj X) := by sorry
