-- Prove2me | Theorems.hex_ac.hex_1b.Thm_GlobalTheory_LetterDenom_den_ne_zero
-- name    : GlobalTheory.LetterDenom.den_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:19:37.393337+00:00
-- url     : https://prove2.me/theorems/ac1beae8-d91f-5563-b233-4f12cc16540a
-- title:
--   Letter Denom: den ne zero
-- statement:
--   The Letter Denom construction uses the den ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcLetterRingOverDVRPolynomialDenominators.lean#L102-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcLetterRingOverDVRPolynomialDenominators.lean#L102-L108

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_8b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLetterRingOverDVRPolynomialDenominators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LetterDenom
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.LetterDenom.den_ne_zero (Dw : Datum H) (V : Type) [CommRing V] [IsDomain V] {ϖ : V} (hϖ : ϖ ≠ 0) :
    MvPolynomial.C (PowerSeries.C ϖ * PowerSeries.X) * arcDetR Dw V ≠ 0 := by sorry
