-- Prove2me | Theorems.hex_77.hex_8e.Thm_CrystallineSemistableComparison_Onto_core
-- name    : CrystallineSemistableComparison.Onto.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:09:35.545341+00:00
-- url     : https://prove2.me/theorems/778eef31-5d0b-5ee2-afc6-29d10977e362
-- title:
--   Onto: core
-- statement:
--   The Onto construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/Tgt.lean#L16-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/Tgt.lean#L16-L97

import Definitions.hex_a2.hex_16.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_RhsF
import Definitions.hex_ec.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_Tgt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.Onto.core (hC : CupLaws) (hS : Slant) (P : HTPre l K) {M : Model l K} (hM : M.Sm) {d : ℕ} (Dt : Dat hC P M d)
    (hfin : FiniteDimensional ℚ_[l] (M.V (2 + 2 * d))) (hI : P.Inj M (2 + 2 * d)) {a' n : ℕ} (x : Hdg M.q a' n) :
    tgt hC x Dt.N ∈ Sp P M n := by sorry
