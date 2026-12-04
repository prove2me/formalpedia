-- Prove2me | Theorems.hex_d1.hex_7e.Thm_GlobalTheory_PeriodFormCompare_vPsiAt_eq_mul
-- name    : GlobalTheory.PeriodFormCompare.vPsiAt_eq_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:08:51.071215+00:00
-- url     : https://prove2.me/theorems/d17eae72-42d0-5efd-b92d-e59639e7b7d5
-- title:
--   Period Form Compare: v Psi At eq mul
-- statement:
--   The Period Form Compare construction uses the v Psi At eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPsiCoordOfIsPsiCoord.lean#L223-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPsiCoordOfIsPsiCoord.lean#L223-L232

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
variable {φ : FractionRing R →+* C}

theorem GlobalTheory.PeriodFormCompare.vPsiAt_eq_mul (hφ : IsCentred φ) {p : ℕ} (hp : IsOverPrime R p) {D : DegPre R} {χ : D.X}
    (hI : D.PsiIn χ ⊤) :
    vPsiAt D (φ.comp (algebraMap R (FractionRing R))) p χ = psiOrdAt_vp hφ hp D χ * -Real.logb p ‖(p : C)‖ := by sorry
