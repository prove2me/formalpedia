-- Prove2me | Theorems.hex_7c.hex_ba.Thm_LateralTheory_E_LeafUnitAWPf_sub_zero_self
-- name    : LateralTheory.E.LeafUnitAWPf.sub_zero_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:41:05.876577+00:00
-- url     : https://prove2.me/theorems/7cba3dcf-239a-556a-85d9-ed1e75be8884
-- title:
--   Leaf Unit AWPf: sub zero self
-- statement:
--   The Leaf Unit AWPf construction uses the sub zero self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitAWPf.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitAWPf.lean#L18-L22

import Definitions.hex_08.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafRingUnitPf
import Definitions.hex_82.hex_d6.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitAWPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitAWPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafRingUnitPf

theorem LateralTheory.E.LeafUnitAWPf.sub_zero_self {E : Spc} {N : ℕ} {U : Scheme.{0}} (x : Sx E N U) (h : 0 + N ≤ N) : x.sub 0 N h = x := by sorry
