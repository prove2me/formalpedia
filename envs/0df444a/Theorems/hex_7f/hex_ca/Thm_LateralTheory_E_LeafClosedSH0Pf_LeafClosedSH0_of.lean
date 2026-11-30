-- Prove2me | Theorems.hex_7f.hex_ca.Thm_LateralTheory_E_LeafClosedSH0Pf_LeafClosedSH0_of
-- name    : LateralTheory.E.LeafClosedSH0Pf.LeafClosedSH0_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:57:52.02141+00:00
-- url     : https://prove2.me/theorems/7fca55dc-04bc-454f-acf9-5d9ca8b193ab
-- title:
--   Leaf Closed SH0 Pf: Leaf Closed SH0 of
-- statement:
--   The Leaf Closed SH0 Pf construction uses the Leaf Closed SH0 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/A9OfA0A1EigenbasisA6.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/A9OfA0A1EigenbasisA6.lean#L59-L66

import Definitions.hex_29.hex_17.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBPf
import Definitions.hex_07.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_A9OfA0A1EigenbasisA6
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafClosedSH0Pf
open LateralTheory.E.E4 LateralTheory.E.LeafVanBPf

theorem LateralTheory.E.LeafClosedSH0Pf.LeafClosedSH0_of (hS : LeafSHSieve) (hQ : LeafSHQuot) (hE : LeafEmptySec) (hP : LeafPrimLift) :
    LeafClosedSH0 := by sorry
