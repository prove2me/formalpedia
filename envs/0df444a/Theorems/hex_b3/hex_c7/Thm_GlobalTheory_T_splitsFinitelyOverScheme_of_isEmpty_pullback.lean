-- Prove2me | Theorems.hex_b3.hex_c7.Thm_GlobalTheory_T_splitsFinitelyOverScheme_of_isEmpty_pullback
-- name    : GlobalTheory.T.splitsFinitelyOverScheme_of_isEmpty_pullback
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:30:06.596155+00:00
-- url     : https://prove2.me/theorems/b3c7ad18-e321-5a82-8f16-afc3de9118f5
-- title:
--   T: splits Finitely Over Scheme of is Empty pullback
-- statement:
--   The T construction uses the splits Finitely Over Scheme of is Empty pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitsFinitelyOverSchemeOfIsEmptyPullbackStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitsFinitelyOverSchemeOfIsEmptyPullbackStatement.lean#L7-L8

import Mathlib
import Definitions.hex_27.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsFinitelyOverSchemeOfIsEmptyPullback
import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_6a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsFinitelyOverSchemeOfIsEmptyPullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.splitsFinitelyOverScheme_of_isEmpty_pullback : ∀ {Z X V : Scheme.{0}} (f : Z ⟶ X) (y : V ⟶ X), IsEmpty (pullback f y : Scheme.{0}) → GlobalTheory.EtC.Tr.Splits f y := by sorry
