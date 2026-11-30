-- Prove2me | Theorems.hex_9a.hex_44.Thm_OAI_PiExponent_LiteralAnalytic_norm_actual_summand_le_q68
-- name    : OAI.PiExponent.LiteralAnalytic.norm_actual_summand_le_q68
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-28T08:26:41.180254+00:00
-- url     : https://prove2.me/theorems/9a44e7b2-67d2-449a-b563-4a57982c56a2
-- title:
--   OAI.PiExponent.LiteralAnalytic.norm_actual_summand_le_q68: intermediate lemma from OpenAI, The irrationality exponent of pi is 2 (result family 017)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.PiExponent.main`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The irrationality exponent of pi is 2 (result family 017)*, OpenAI Math Release, September 24, 2026, result family 17, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.PiExponent.LiteralAnalytic.norm_actual_summand_le` of [lean/OAI/NumberTheory/PiExponent/Analysis/LiteralAnalyticSummand.lean](https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/PiExponent/Analysis/LiteralAnalyticSummand.lean) at commit 1581d4c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.PiExponent.LiteralAnalytic`, with `open scoped BigOperators`, `open DeterminantContradiction`):
--
--   ```lean
--   theorem norm_actual_summand_le_q68 {nu : ℝ} (d : FixedData nu) (hnu : 0 ≤ nu)
--       {H : ℝ} (hH : 0 < H) (selection : Row d H → Column d H) (f : ChoiceFamily d H) :
--       ‖(∏ r, choiceScalar d r (f r)) * (choiceMatrix d selection f).det‖ ≤
--       Real.exp ((actualRowCount d H : ℝ) * H *
--         (d.analyticError + Collision.collisionRemainder (actualRowCount d H) H +
--           max (-collisionRate d H)
--             (-nu * ((d.base.A : ℝ) * (1 - d.base.eta) - actualMean d H))))
--   ```
--
--   **Definitions.** The statement is written with `OAI.PiExponent.AdmissibleParameters` and `OAI.PiExponent.Parameters` (definitions bundle `OAIQ068A000` of this split); `OAI.PiExponent.Arithmetic.lcmConstant` (definitions bundle `OAIQ068A005` of this split); `OAI.PiExponent.Collision.collisionRemainder` and `OAI.PiExponent.DeterminantContradiction.collisionConstant` (definitions bundle `OAIQ068A006` of this split); `OAI.PiExponent.InterpolationMatrix.rowWeights` and `OAI.PiExponent.MatrixArithmetic.logWeights` (definitions bundle `OAIQ068A007` of this split); `OAI.PiExponent.DeterminantContradiction.FixedData` (definitions bundle `OAIQ068A016` of this split); `OAI.PiExponent.strictWeightedSimplex` and `OAI.PiExponent.AdmissibleParameters.analyticError` (definitions bundle `OAIQ068A017` of this split); `OAI.PiExponent.DeterminantContradiction.Column`, `OAI.PiExponent.DeterminantContradiction.Row`, `OAI.PiExponent.DeterminantContradiction.actualMean`, `OAI.PiExponent.DeterminantContradiction.actualRowCount`, `OAI.PiExponent.DeterminantContradiction.collisionRate`, `OAI.PiExponent.DeterminantContradiction.finiteDenominators`, `OAI.PiExponent.LiteralAnalytic.ChoiceFamily`, `OAI.PiExponent.LiteralAnalytic.choiceMatrix` and `OAI.PiExponent.LiteralAnalytic.choiceScalar` (definitions bundle `OAIQ068A025` of this split).
--
--   **Used by.** The proof of `OAI.PiExponent.LiteralAnalytic.analyticAggregate_q68` of this split imports it.
-- source:
--   OpenAI, The irrationality exponent of pi is 2 (result family 017), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 17; paper: https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/PiExponent/Analysis/LiteralAnalyticSummand.lean (declaration OAI.PiExponent.LiteralAnalytic.norm_actual_summand_le)

import Mathlib
import Definitions.hex_e9.hex_eb.Def_OAIQ068A025

section

attribute [-instance] _root_.OAI.PiExponent.ClosedImmersionSerreTransfer.pushforward_flasque _root_.OAI.PiExponent.CurveCycle.finite_componentsThrough _root_.OAI.PiExponent.CurveFinitePushforwardCoherent.pushforward_isFinitePresentation _root_.OAI.PiExponent.FiniteGlobalPresentation.presentation_map_isFinite _root_.OAI.PiExponent.fromSpecStalk_stalkMap_isIso _root_.OAI.PiExponent.instFiniteTypeSubtypeMvPolynomialMemSubmoduleHomogeneousSubmoduleOfNatNatOfFinite_solutions _root_.OAI.PiExponent.instIsScalarTowerSubtypeMvPolynomialMemSubmoduleHomogeneousSubmoduleOfNatNat_solutions _root_.OAI.PiExponentJets.PolynomialLocalResidueResolution.primeResidueImage_isPrime _root_.OAI.PiExponentSeshadri.ClosedPushforward.preservesEpis _root_.OAI.PiExponentSeshadri.ClosedPushforward.preservesFiniteColimits _root_.OAI.PiExponentSeshadri.ClosedPushforward.preservesHomology _root_.OAI.PiExponentSeshadri.FlasqueCohomology.moduleSheafHasExt _root_.OAI.PiExponentSeshadri.Geometry.opensMap_final _root_.OAI.PiExponentSeshadri.Geometry.schemeHasExt _root_.OAI.PiExponentSeshadri.Geometry.sheafHomModule _root_.OAI.PiExponentSeshadri.Geometry.sheafLinear _root_.OAI.PiExponentSeshadri.LaurentLattices.instIsPrincipalIdealRingLaurentPolynomial_solutions _root_.OAI.PiExponentSeshadri.LaurentLattices.laurent_finiteType _root_.OAI.PiExponentSeshadri.ModuleGrothendieck.presheafAB5 _root_.OAI.PiExponentSeshadri.ModuleGrothendieck.presheafGrothendieck _root_.OAI.PiExponentSeshadri.ModuleGrothendieck.presheafHasSeparator _root_.OAI.PiExponentSeshadri.ModuleGrothendieck.sheafAB5 _root_.OAI.PiExponentSeshadri.ModuleGrothendieck.sheafGrothendieck _root_.OAI.PiExponentSeshadri.ModuleGrothendieck.sheafHasSeparator _root_.OAI.PiExponentSeshadri.ModuleSheafExact.toSheafPreservesColimit _root_.OAI.PiExponentSeshadri.ModuleSheafExact.toSheafPreservesColimits _root_.OAI.PiExponentSeshadri.ProjectiveGeometry.homogeneous_isReduced _root_.OAI.PiExponentSeshadri.ProjectiveGeometry.proj_irreducible _root_.OAI.PiExponentSeshadri.ProjectiveGeometry.proj_isIntegral _root_.OAI.PiExponentSeshadri.ProjectiveGeometry.proj_isReduced _root_.OAI.PiExponentSeshadri.ReesGrading.polynomial_isReduced _root_.OAI.PiExponentSeshadri.RestrictionExact.restriction_additive _root_.OAI.PiExponentSeshadri.RestrictionExact.restriction_flasque _root_.OAI.PiExponentSeshadri.RestrictionExact.restriction_mono _root_.OAI.PiExponentSeshadri.RestrictionExact.restriction_preservesFiniteLimits _root_.OAI.PiExponentSeshadri.RestrictionExact.restriction_preservesMonomorphisms _root_.OAI.PiExponentSeshadri.TildeExact.map_mono _root_.OAI.PiExponentSeshadri.TildeExact.preservesFiniteLimits _root_.OAI.PiExponentSeshadri.TildeExact.preservesHomology _root_.OAI.PiExponentSeshadri.TildeExact.preservesMonomorphisms _root_.OAI.PiExponentSeshadri.TildeFlasque.tilde_injective_isFlasque _root_.OAI.PiExponentSiegel.W58.cotangentQuotientScalarTower
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open scoped BigOperators

namespace PiExponent.LiteralAnalytic
open DeterminantContradiction

theorem norm_actual_summand_le_q68 {nu : ℝ} (d : FixedData nu) (hnu : 0 ≤ nu)
    {H : ℝ} (hH : 0 < H) (selection : Row d H → Column d H) (f : ChoiceFamily d H) :
    ‖(∏ r, choiceScalar d r (f r)) * (choiceMatrix d selection f).det‖ ≤
    Real.exp ((actualRowCount d H : ℝ) * H *
      (d.analyticError + Collision.collisionRemainder (actualRowCount d H) H +
        max (-collisionRate d H)
          (-nu * ((d.base.A : ℝ) * (1 - d.base.eta) - actualMean d H)))) := by
  sorry

end PiExponent.LiteralAnalytic

end OAI
end
