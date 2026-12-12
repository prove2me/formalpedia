-- Prove2me | Theorems.hex_88.hex_25.Thm_GlobalTheory_HTSympCover_omegaStd_cast
-- name    : GlobalTheory.HTSympCover.omegaStd_cast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:45:16.050489+00:00
-- url     : https://prove2.me/theorems/8825ce24-1070-583f-a3d6-5ef7622dac7e
-- title:
--   HTSymp Cover: omega Std cast
-- statement:
--   The HTSymp Cover construction uses the omega Std cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticLevelTwistBySimilitude.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticLevelTwistBySimilitude.lean#L24-L26

import Mathlib
import Definitions.hex_d1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaAwayPowSelf
import Definitions.hex_b5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticLevelTwistBySimilitude
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.HTSympCover
noncomputable section
open GlobalTheory GlobalTheory.HTSympCover

theorem GlobalTheory.HTSympCover.omegaStd_cast {h : ℕ} (M : ℕ) (u v : Fin h ⊕ Fin h → ℤ) :
    ((omegaStd u v : ℤ) : ZMod M) = omegaMod M (reduceMod M u) (reduceMod M v) := by sorry
