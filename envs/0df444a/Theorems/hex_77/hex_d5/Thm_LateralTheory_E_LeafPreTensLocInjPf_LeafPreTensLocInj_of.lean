-- Prove2me | Theorems.hex_77.hex_d5.Thm_LateralTheory_E_LeafPreTensLocInjPf_LeafPreTensLocInj_of
-- name    : LateralTheory.E.LeafPreTensLocInjPf.LeafPreTensLocInj_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:58:45.529029+00:00
-- url     : https://prove2.me/theorems/77d58ddf-f859-57f9-9c44-92ad7e164679
-- title:
--   Leaf Pre Tens Loc Inj Pf: Leaf Pre Tens Loc Inj of
-- statement:
--   The Leaf Pre Tens Loc Inj Pf construction uses the Leaf Pre Tens Loc Inj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPreTensLocInjPf.lean#L74-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPreTensLocInjPf.lean#L74-L126

import Definitions.hex_20.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensMonoPf
import Definitions.hex_b1.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LeafPreTensLocInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafPreTensLocInjPf
open LateralTheory.E.LeafTensMonoPf LateralTheory.E.LeafTwPairExistsPf LateralTheory.E.LeafPairExtPf2

theorem LateralTheory.E.LeafPreTensLocInjPf.LeafPreTensLocInj_of (hS : LeafTw0LocSplit) : LeafPreTensLocInj := by sorry
