-- Prove2me | Theorems.hex_87.hex_65.Thm_GlobalTheory_ShortLiftInvariance_shortValAt_smul
-- name    : GlobalTheory.ShortLiftInvariance.shortValAt_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:11:31.154924+00:00
-- url     : https://prove2.me/theorems/8765db6f-b237-5fdb-b3c6-1c9923252809
-- title:
--   Short Lift Invariance: short Val At smul
-- statement:
--   The Short Lift Invariance construction uses the short Val At smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/CoverMulShortThetaSeriesIndepOfFramedLift.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/CoverMulShortThetaSeriesIndepOfFramedLift.lean#L19-L36

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsQuotEquiv
import Definitions.hex_0f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevMoveOfFrOver
import Definitions.hex_1c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLawsStatement
import Definitions.hex_d5.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueUnderLevelMoveStatement
import Definitions.hex_22.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoverMulShortThetaSeriesIndepOfFramedLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShortLiftInvariance

theorem GlobalTheory.ShortLiftInvariance.shortValAt_smul {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
    {l : Level H} (Xo : Moduli Dw l) (c : Coeff l) (nab : NabV Xo c) {n : ℕ}
    (w w' : (Fin n → LevQ Dw l) → c.F) (t : c.F) (hw : ∀ q, w' q = t * w q)
    (Λ : GenLat E n) (β : c.F) (N : ℕ) (P : MvPolynomial (LtN Dw n) c.F)
    {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) (v : S)
    (h : ShortValAt Xo c nab w Λ β N P y v) :
    ShortValAt Xo c nab w' Λ β N P y (algebraMap c.F S t * v) := by sorry
