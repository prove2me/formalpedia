-- Prove2me | Theorems.hex_66.hex_7a.Thm_GlobalTheory_LocalLelong_dbarAt_fun
-- name    : GlobalTheory.LocalLelong.dbarAt_fun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:21:17.40148+00:00
-- url     : https://prove2.me/theorems/667a631f-5a9e-5776-8da1-9de3cc2e1aba
-- title:
--   Local Lelong: dbar At fun
-- statement:
--   The Local Lelong construction uses the dbar At fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoFlagsSineSquaredIdentity.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoFlagsSineSquaredIdentity.lean#L60-L64

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_1b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoFlagRationalSections
import Definitions.hex_ba.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernIsometricEq
import Definitions.hex_f4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLinearLocal
import Definitions.hex_d7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoFlagsSineSquaredIdentity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocalLelong
open Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.HermFrame (kappa)
variable {n : ℕ}

theorem GlobalTheory.LocalLelong.dbarAt_fun (u : V n → ℂ) (v : V n) :
    dbarAt (fun x => algebraMap ℂ (Alt n) (u x)) v = ∑ a, dbar u v (coordVec a) • dzb a := by sorry
