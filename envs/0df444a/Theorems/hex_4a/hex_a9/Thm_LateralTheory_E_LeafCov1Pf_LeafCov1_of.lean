-- Prove2me | Theorems.hex_4a.hex_a9.Thm_LateralTheory_E_LeafCov1Pf_LeafCov1_of
-- name    : LateralTheory.E.LeafCov1Pf.LeafCov1_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:55:16.762168+00:00
-- url     : https://prove2.me/theorems/4aa99f9f-3323-5abe-8332-6e9e056cc2cf
-- title:
--   Leaf Cov1 Pf: Leaf Cov1 of
-- statement:
--   The Leaf Cov1 Pf construction uses the Leaf Cov1 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCov1Of.lean#L26-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCov1Of.lean#L26-L60

import Definitions.hex_60.hex_1a.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingOf
import Definitions.hex_23.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LeafCov1Of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafCov1Pf
open LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcRingPf

theorem LateralTheory.E.LeafCov1Pf.LeafCov1_of (_hE : LeafExc) : LeafCov1 := by sorry
