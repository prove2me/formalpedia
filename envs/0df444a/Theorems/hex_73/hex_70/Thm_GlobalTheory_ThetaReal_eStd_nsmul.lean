-- Prove2me | Theorems.hex_73.hex_70.Thm_GlobalTheory_ThetaReal_eStd_nsmul
-- name    : GlobalTheory.ThetaReal.eStd_nsmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:32:05.783947+00:00
-- url     : https://prove2.me/theorems/737076eb-58ae-5062-bb57-60c841099746
-- title:
--   Theta Real: e Std nsmul
-- statement:
--   The Theta Real construction uses the e Std nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsOperators.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsOperators.lean#L23-L25

import Mathlib
import Definitions.hex_9b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueOfBasis
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaReal

theorem GlobalTheory.ThetaReal.eStd_nsmul (g M r : ℕ) (a b : Fin g ⊕ Fin g → ZMod M) : eStd g M a (r • b) = r • eStd g M a b := by sorry
