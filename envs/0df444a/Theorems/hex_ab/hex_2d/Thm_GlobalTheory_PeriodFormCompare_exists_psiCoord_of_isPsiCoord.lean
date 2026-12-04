-- Prove2me | Theorems.hex_ab.hex_2d.Thm_GlobalTheory_PeriodFormCompare_exists_psiCoord_of_isPsiCoord
-- name    : GlobalTheory.PeriodFormCompare.exists_psiCoord_of_isPsiCoord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:55:37.065352+00:00
-- url     : https://prove2.me/theorems/ab2da885-eb4d-545f-822d-9875c9aafe6f
-- title:
--   Period Form Compare: exists psi Coord of is Psi Coord
-- statement:
--   The Period Form Compare construction uses the exists psi Coord of is Psi Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPsiCoordOfIsPsiCoord.lean#L56-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPsiCoordOfIsPsiCoord.lean#L56-L64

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

theorem GlobalTheory.PeriodFormCompare.exists_psiCoord_of_isPsiCoord [IsLocalRing R] {D : DegPre R} {χ : D.X} (hI : D.PsiIn χ ⊤)
    {x : (FractionRing R)ˣ} (hx : IsPsiCoord D χ x) :
    ∃ r, PsiCoord D χ r ∧ x.val = algebraMap R (FractionRing R) r := by sorry
