-- Prove2me | Theorems.hex_91.hex_45.Thm_LateralTheory_E_LeafActSheafPf_LeafActSheaf_of
-- name    : LateralTheory.E.LeafActSheafPf.LeafActSheaf_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:08:43.953135+00:00
-- url     : https://prove2.me/theorems/9145e41f-da12-5b95-9078-ada8451b312f
-- title:
--   Leaf Act Sheaf Pf: Leaf Act Sheaf of
-- statement:
--   The Leaf Act Sheaf Pf construction uses the Leaf Act Sheaf of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafActSheafPf.lean#L184-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafActSheafPf.lean#L184-L193

import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
import Definitions.hex_5c.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafActSheafPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafActSheafPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafUnitActPfAug LateralTheory.E.LeafUnitPairPf LateralTheory.E.LeafUnitActPf
variable {q : ℕ}

theorem LateralTheory.E.LeafActSheafPf.LeafActSheaf_of : LeafActSheaf := by sorry
