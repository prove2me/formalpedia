-- Prove2me | Theorems.hex_80.hex_c0.Thm_LateralTheory_E_LeafTrdegDimPf_trdeg_le_card
-- name    : LateralTheory.E.LeafTrdegDimPf.trdeg_le_card
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:27.943284+00:00
-- url     : https://prove2.me/theorems/80c0fcc7-8862-5208-9a71-3c9638d74176
-- title:
--   Leaf Trdeg Dim Pf: trdeg le card
-- statement:
--   The Leaf Trdeg Dim Pf construction uses the trdeg le card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTrdegDimPf.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTrdegDimPf.lean#L8-L16

import Definitions.hex_55.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveVCut
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_7c.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_LeafTrdegDimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.LeafTrdegDimPf
open Algebra

theorem LateralTheory.E.LeafTrdegDimPf.trdeg_le_card (k F : Type) [Field k] [Field F] [Algebra k F] (s : Finset F)
    (h : Algebra.IsAlgebraic (IntermediateField.adjoin k (s : Set F)) F) :
    Algebra.trdeg k F ≤ (s.card : Cardinal) := by sorry
