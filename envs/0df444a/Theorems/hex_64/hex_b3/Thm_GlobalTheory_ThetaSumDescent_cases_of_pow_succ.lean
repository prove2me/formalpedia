-- Prove2me | Theorems.hex_64.hex_b3.Thm_GlobalTheory_ThetaSumDescent_cases_of_pow_succ
-- name    : GlobalTheory.ThetaSumDescent.cases_of_pow_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:55:25.268777+00:00
-- url     : https://prove2.me/theorems/64b33202-3385-527e-b3bf-4972fc7aeea2
-- title:
--   Theta Sum Descent: cases of pow succ
-- statement:
--   The Theta Sum Descent construction uses the cases of pow succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemCuspOfThetaSum.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemCuspOfThetaSum.lean#L34-L41

import Mathlib
import Definitions.hex_5d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaClassSumDominantWeightIsCuspForm
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_01.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecOfMoveInv
import Definitions.hex_b1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCuspOfThetaSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory GlobalTheory.ThetaSumDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}

theorem GlobalTheory.ThetaSumDescent.cases_of_pow_succ {z : ℂ} {e : ℕ} (he : 0 < e) (hz : z ^ (e + 1) = z) :
    ‖z + 1 - z ^ e‖ = 1 ∧ ‖1 - (z ^ e + z ^ e)‖ = 1 := by sorry
