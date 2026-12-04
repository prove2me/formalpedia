-- Prove2me | Theorems.hex_aa.hex_a7.Thm_GlobalTheory_PeriodBorel_loc_borel
-- name    : GlobalTheory.PeriodBorel.loc_borel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:17:05.24297+00:00
-- url     : https://prove2.me/theorems/aaa7f807-ec12-5927-a365-d648a58e6582
-- title:
--   Period Borel: loc borel
-- statement:
--   The Period Borel construction uses the loc borel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FramesDifferByIsometryAndTriangularOfPeriods.lean#L109-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FramesDifferByIsometryAndTriangularOfPeriods.lean#L109-L217

import Mathlib
import Definitions.hex_c4.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryOfSabMap
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Definitions.hex_5e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsUnitGramFrameBorelChange
import Definitions.hex_c0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CabsDiagEqOne
import Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_UnitFramesGeneratorRatioModulusOne
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BlockTriangularOfMulEqOne
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FramesDifferByIsometryAndTriangularOfPeriods
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.LevelCusp
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.PeriodBorel
open GlobalTheory.FramePeriod
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.PeriodBorel.loc_borel (X : Data E r) (τ : E →+* ℂ) (M M' : Matrix (Fin r) (Fin r) ℂ) (hM : M.det ≠ 0)
    (hM' : M'.det ≠ 0) (A A' : ℕ → ℕ → ℂ) (hA : ∀ i j, j < i → A i j = 0) (hA' : ∀ i j, j < i → A' i j = 0)
    (h1 : ∀ i < r - X.p0, ∀ v ∈ X.Λ, natPer τ X.Gm X.p0 M' (Data.emb τ v) (X.p0 + i) =
      ∑ j ∈ Finset.range (r - X.p0), A i j * natPer τ X.Gm X.p0 M (Data.emb τ v) (X.p0 + j))
    (h2 : ∀ i < X.p0, ∀ v ∈ X.Λ, natPer τ X.Gm X.p0 M' (Data.emb τ v) (X.p0 - 1 - i) =
      ∑ j ∈ Finset.range X.p0, A' i j * natPer τ X.Gm X.p0 M (Data.emb τ v) (X.p0 - 1 - j)) :
    (∀ a c : Fin r, c < a → (M⁻¹ * M') a c = 0) ∧
      ((∀ a, ‖(M⁻¹ * M') a a‖ = 1) → (∀ i < r - X.p0, ‖A i i‖ = 1) ∧ ∀ i < X.p0, ‖A' i i‖ = 1) := by sorry
