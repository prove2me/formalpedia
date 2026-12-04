-- Prove2me | Theorems.hex_7f.hex_28.Thm_GlobalTheory_ArcCM_PeriodObj_exists_lat_move
-- name    : GlobalTheory.ArcCM.PeriodObj.exists_lat_move
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:47:46.275487+00:00
-- url     : https://prove2.me/theorems/7f28a25d-1d21-59ef-bf8d-d6612d1bad67
-- title:
--   Period Obj: exists lat move
-- statement:
--   The Period Obj construction uses the exists lat move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsCmObjOfPeriod.lean#L30-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsCmObjOfPeriod.lean#L30-L51

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPointOfIsPeriod
import Definitions.hex_4e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PointEqIffIsometryClosed
import Definitions.hex_36.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TensorObjectAndCurveExistsIff
import Definitions.hex_6c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCmObjOfPeriod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
noncomputable section
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.PeriodObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {D D' : Datum H}
  {g : ℕ} {ty : Fin g → (E →+* ℂ)} {P : D.La →+ (Fin g → ℂ)} {P' : D'.La →+ (Fin g → ℂ)}

theorem GlobalTheory.ArcCM.PeriodObj.exists_lat_move (hP : IsPeriod D ty P) (hP' : IsPeriod D' ty P') (gam : D.La ≃ₗ[𝓞 E] D'.La)
    (h : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (hE : ∀ a b, D'.EF (gam a) (gam b) = D.EF a b)
    (hh : ∀ a, P' (gam a) = h (P a)) {p q : ℕ} (Z : GlobalTheory.CM.CMLat hP p q) :
    ∃ Z' : GlobalTheory.CM.CMLat hP' p q, Z'.hh = Z.hh := by sorry
