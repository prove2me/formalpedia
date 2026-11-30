-- Prove2me | Theorems.hex_b0.hex_f8.Thm_GlobalTheory_FrameMatch_fj_lact_rmul
-- name    : GlobalTheory.FrameMatch.fj_lact_rmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:08:51.07371+00:00
-- url     : https://prove2.me/theorems/b0f8d435-5ddd-5b1a-a09f-8100efc3cdf2
-- title:
--   Frame Match: fj lact rmul
-- statement:
--   The Frame Match construction uses the fj lact rmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FjEqZeroIffOfSameExp.lean#L36-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FjEqZeroIffOfSameExp.lean#L36-L51

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_4e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcEqFlowOrbit
import Definitions.hex_d0.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardCompLePeriodSpaces
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUnique
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEqNsmulOfDvdPairing
import Definitions.hex_12.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PerFrLact
import Definitions.hex_fb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryMatrixOfLatticeIsometry
import Definitions.hex_73.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_TransvectionPeriodicity
import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_5c.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FjEqZeroIffOfSameExp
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
open scoped Matrix
open GlobalTheory GlobalTheory.FrameMatch
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.FrameMatch.fj_lact_rmul (X : Data E r) {la : Wt X.Ψ r} {P : Frame X.Ψ r → ℂ} (hP : X.IsSec la P) {gm : GL (Fin r) E}
    (hgm : gm ∈ X.Γ) {ξ : Fin r → E} (hξ : herm X.Gm ξ ξ = 0) (ν : X.Ψ → ℝ) {x b : Frame X.Ψ r} (hx : x ∈ X.dom)
    (hb : b ∈ Bor X.Ψ r) :
    X.fj la ((gm : Matrix (Fin r) (Fin r) E) *ᵥ ξ) ν P (rmul (lact gm x) b) =
      bchar la b * X.χ la gm * X.fj la ξ ν P x := by sorry
