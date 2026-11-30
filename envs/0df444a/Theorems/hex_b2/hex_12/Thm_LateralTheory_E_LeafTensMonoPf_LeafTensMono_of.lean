-- Prove2me | Theorems.hex_b2.hex_12.Thm_LateralTheory_E_LeafTensMonoPf_LeafTensMono_of
-- name    : LateralTheory.E.LeafTensMonoPf.LeafTensMono_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:56:18.568868+00:00
-- url     : https://prove2.me/theorems/b2121bab-ebb6-5a26-8442-83d479852f10
-- title:
--   Leaf Tens Mono Pf: Leaf Tens Mono of
-- statement:
--   The Leaf Tens Mono Pf construction uses the Leaf Tens Mono of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensMonoPf.lean#L80-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensMonoPf.lean#L80-L93

import Definitions.hex_b6.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtTensPf
import Definitions.hex_20.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensMonoPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTensMonoPf
open LateralTheory.E.LeafTwPairExistsPf LateralTheory.E.LeafPairExtPf2

theorem LateralTheory.E.LeafTensMonoPf.LeafTensMono_of (hL : LeafPreTensLocInj) : LateralTheory.E.LeafExtTensPf.LeafTensMono := by sorry
