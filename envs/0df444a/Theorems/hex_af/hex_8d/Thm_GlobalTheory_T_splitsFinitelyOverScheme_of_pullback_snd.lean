-- Prove2me | Theorems.hex_af.hex_8d.Thm_GlobalTheory_T_splitsFinitelyOverScheme_of_pullback_snd
-- name    : GlobalTheory.T.splitsFinitelyOverScheme_of_pullback_snd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:29:53.380561+00:00
-- url     : https://prove2.me/theorems/af8dc99a-00c8-4126-933b-00fd3af08fbb
-- title:
--   T: splits Finitely Over Scheme of pullback snd
-- statement:
--   The T construction uses the splits Finitely Over Scheme of pullback snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitsFinitelyOverSchemeOfPullbackSndStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitsFinitelyOverSchemeOfPullbackSndStatement.lean#L7-L8

import Mathlib
import Definitions.hex_14.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsFinitelyOverSchemeOfPullbackSnd
import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_73.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsFinitelyOverSchemeOfPullbackSndStatement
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

theorem GlobalTheory.T.splitsFinitelyOverScheme_of_pullback_snd : ∀ {Z X S V : Scheme.{0}} (f : Z ⟶ X) (x : S ⟶ X) (v : V ⟶ S), GlobalTheory.EtC.Tr.Splits (pullback.snd f x) v → GlobalTheory.EtC.Tr.Splits f (v ≫ x) := by sorry
