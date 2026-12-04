-- Prove2me | Theorems.hex_5b.hex_c5.Thm_GlobalTheory_PeriodFormCompare_exists_readsAt
-- name    : GlobalTheory.PeriodFormCompare.exists_readsAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:40:08.253322+00:00
-- url     : https://prove2.me/theorems/5bc5b2bc-949c-454d-9ddc-25e56c8f01c6
-- title:
--   Period Form Compare: exists reads At
-- statement:
--   The Period Form Compare construction uses the exists reads At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPsiCoordOfIsPsiCoord.lean#L182-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPsiCoordOfIsPsiCoord.lean#L182-L219

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneratorValues
open GlobalTheory GlobalTheory.PeriodFormCompare
variable {R : Type} [CommRing R] [IsDomain R]
variable [IsLocalRing R] {C : Type} [NormedField C]
omit [IsLocalRing R]

theorem GlobalTheory.PeriodFormCompare.exists_readsAt (f : R →+* C) (hle : ∀ r, ‖f r‖ ≤ 1) (p : ℕ) : ∃ v : LatticeVal R ℝ, ReadsAt v f p := by sorry
