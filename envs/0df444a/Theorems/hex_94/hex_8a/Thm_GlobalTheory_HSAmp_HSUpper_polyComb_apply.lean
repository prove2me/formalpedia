-- Prove2me | Theorems.hex_94.hex_8a.Thm_GlobalTheory_HSAmp_HSUpper_polyComb_apply
-- name    : GlobalTheory.HSAmp.HSUpper.polyComb_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:20:07.601433+00:00
-- url     : https://prove2.me/theorems/948a1235-5514-5170-a6bb-4b4abf6e5c81
-- title:
--   HSUpper: poly Comb apply
-- statement:
--   The HSUpper construction uses the poly Comb apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithHilbertSamuelUpperBoundCountRankAmple.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithHilbertSamuelUpperBoundCountRankAmple.lean#L17-L19

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsEqSumAevalBoundedIntCoeffAmpleStatement
import Definitions.hex_ea.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardBoundedHomogeneousIntFormFamiliesStatement
import Definitions.hex_16.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelUpperBoundCountRankAmple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.HSUpper

theorem GlobalTheory.HSAmp.HSUpper.polyComb_apply {K : Type} [Field K] {D δ : ℕ} (x : Fin (D + 1) → K) (w : Fin δ → K) (n : ℕ) (T) :
    polyComb x w n T = ∑ i, MvPolynomial.aeval x (T i : MvPolynomial (Fin (D + 1)) ℤ) * w i := by sorry
