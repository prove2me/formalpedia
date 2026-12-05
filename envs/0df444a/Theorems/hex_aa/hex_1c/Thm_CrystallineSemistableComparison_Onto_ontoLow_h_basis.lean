-- Prove2me | Theorems.hex_aa.hex_1c.Thm_CrystallineSemistableComparison_Onto_ontoLow_h_basis
-- name    : CrystallineSemistableComparison.Onto.ontoLow_h_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T21:00:27.481396+00:00
-- url     : https://prove2.me/theorems/aa1cad1d-cc17-558c-98e0-6b9d6dff3650
-- title:
--   Onto: onto Low h basis
-- statement:
--   The Onto construction uses the onto Low h basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/OntoLow.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/OntoLow.lean#L16-L21

import Definitions.hex_a4.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeTateFromSandwich
import Definitions.hex_e4.hex_37.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_OntoLow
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

theorem CrystallineSemistableComparison.Onto.ontoLow_h_basis (P : HTPre l K) (N : Model l K) (a n : ℕ) (v : N.V n) {m : ℕ}
    (b : Module.Basis (Fin m) K (Hdg N.q a n)) (φ : Module.Dual K (Hdg N.q a n)) :
    P.h N a n v φ = ∑ t, kC K (φ (b t)) * P.h N a n v (b.coord t) := by sorry
