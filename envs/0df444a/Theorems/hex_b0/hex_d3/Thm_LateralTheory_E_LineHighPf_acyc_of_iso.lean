-- Prove2me | Theorems.hex_b0.hex_d3.Thm_LateralTheory_E_LineHighPf_acyc_of_iso
-- name    : LateralTheory.E.LineHighPf.acyc_of_iso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:48:23.353166+00:00
-- url     : https://prove2.me/theorems/b0d3ce1f-a857-53d4-b489-3250a8b85f77
-- title:
--   Line High Pf: acyc of iso
-- statement:
--   The Line High Pf construction uses the acyc of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHighPf.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHighPf.lean#L20-L28

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_b1.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_LineHighPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LineHighPf
open LateralTheory.E.t_E2Cut

theorem LateralTheory.E.LineHighPf.acyc_of_iso {q : ℕ} {W W' : Scheme.{0}} (e : W ≅ W') (h : Acyc q (sch.obj W')) : Acyc q (sch.obj W) := by sorry
