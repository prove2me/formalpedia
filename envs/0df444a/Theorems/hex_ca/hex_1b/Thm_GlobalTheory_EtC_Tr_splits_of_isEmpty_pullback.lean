-- Prove2me | Theorems.hex_ca.hex_1b.Thm_GlobalTheory_EtC_Tr_splits_of_isEmpty_pullback
-- name    : GlobalTheory.EtC.Tr.splits_of_isEmpty_pullback
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:25:57.346215+00:00
-- url     : https://prove2.me/theorems/ca1b8b33-7f2e-5ba8-b0e9-6c5267eacbfc
-- title:
--   Tr: splits of is Empty pullback
-- statement:
--   The Tr construction uses the splits of is Empty pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitsFinitelyOverSchemeOfIsEmptyPullback.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitsFinitelyOverSchemeOfIsEmptyPullback.lean#L7-L15

import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_27.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsFinitelyOverSchemeOfIsEmptyPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr

theorem GlobalTheory.EtC.Tr.splits_of_isEmpty_pullback : ∀ {Z X V : Scheme.{0}} (f : Z ⟶ X) (y : V ⟶ X),
    IsEmpty (pullback f y : Scheme.{0}) → GlobalTheory.EtC.Tr.Splits f y := by sorry
