-- Prove2me | Theorems.hex_55.hex_40.Thm_PositivityTheory_Xgf_HermitianFormSum_hermForm_sum
-- name    : PositivityTheory.Xgf.HermitianFormSum.hermForm_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:58:00.830559+00:00
-- url     : https://prove2.me/theorems/554051c7-2093-4c41-ae1e-3fc8538bf117
-- title:
--   Hermitian Form Sum: herm Form sum
-- statement:
--   The Hermitian Form Sum construction uses the herm Form sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GGramComb.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GGramComb.lean#L16-L34

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_a7.hex_ea.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GGramComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.HermitianFormSum
variable {S : Scheme.{0}}

theorem PositivityTheory.Xgf.HermitianFormSum.hermForm_sum {g n m : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) (a : Fin n → ℂ) (b : Fin m → ℂ)
    (W : Fin n → Fin g → ℂ) (W' : Fin m → Fin g → ℂ) :
    hermForm Hm (∑ i, a i • W i : Fin g → ℂ) (∑ j, b j • W' j : Fin g → ℂ) = ∑ i, ∑ j, a i * star (b j) * hermForm Hm (W i) (W' j) := by sorry
