-- Prove2me | Theorems.hex_88.hex_36.Thm_GlobalTheory_SecJet_topCoeff_scaleA
-- name    : GlobalTheory.SecJet.topCoeff_scaleA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:37:06.431785+00:00
-- url     : https://prove2.me/theorems/88362233-52f4-5c32-a099-7b9074b1acb0
-- title:
--   Sec Jet: top Coeff scale A
-- statement:
--   The Sec Jet construction uses the top Coeff scale A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetValueTangentCombinationSmul.lean#L174-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetValueTangentCombinationSmul.lean#L174-L176

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_07.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetValueTangentCombinationSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open GlobalTheory GlobalTheory.SecJet
variable {R : Type} [CommRing R]

theorem GlobalTheory.SecJet.topCoeff_scaleA (a : R) (k : ℕ) (e : EpsAlg R k) : topCoeff R k (scaleA a k e) = a ^ k * topCoeff R k e := by sorry
