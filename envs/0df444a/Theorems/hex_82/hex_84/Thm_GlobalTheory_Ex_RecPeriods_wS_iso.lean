-- Prove2me | Theorems.hex_82.hex_84.Thm_GlobalTheory_Ex_RecPeriods_wS_iso
-- name    : GlobalTheory.Ex.RecPeriods.wS_iso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T13:05:55.125849+00:00
-- url     : https://prove2.me/theorems/828429f8-f868-4bd9-bc49-f0c4029b5f7b
-- title:
--   Rec Periods: w S iso
-- statement:
--   The Rec Periods construction uses the w S iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsoOnG.lean#L56-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsoOnG.lean#L56-L71

import Mathlib
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotAllMatchRankZero
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MulqLawsStatement
import Definitions.hex_22.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosed
import Definitions.hex_f6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoOnG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.RecPeriods
variable {O : Type} [CommRing O] {B B' : NumB O} (I : NumB.Iso B B')

theorem GlobalTheory.Ex.RecPeriods.wS_iso (k : ℕ) (hk : Odd k) (x : B.A) (hx : x ^ k = 1) :
    B'.wS k (I.φ x) 1 1 * I.h x ^ k = B.wS k x 1 1 := by sorry
