-- Prove2me | Theorems.hex_89.hex_2c.Thm_GlobalTheory_MixDens_Canon_hasDerivAt_logMinor
-- name    : GlobalTheory.MixDens.Canon.hasDerivAt_logMinor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:15:16.417018+00:00
-- url     : https://prove2.me/theorems/892cd267-cb1c-54ab-b4fb-75f39a9b1474
-- title:
--   Canon: has Deriv At log Minor
-- statement:
--   The Canon construction uses the has Deriv At log Minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobiDensityWeightedThetaIntegralZero.lean#L91-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobiDensityWeightedThetaIntegralZero.lean#L91-L101

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_6e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralLeadingMinorFlagDensityPosDef
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_StarInvMulVecDotProductMulVecInvMulVec
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.MixDens
open GlobalTheory.FlagFibre (Low uni dens)
open scoped ComplexOrder MatrixOrder
open GlobalTheory GlobalTheory.MixDens GlobalTheory.MixDens.Canon
variable {m : ℕ}

theorem GlobalTheory.MixDens.Canon.hasDerivAt_logMinor (G K : Matrix (Fin m) (Fin m) ℂ) {t : ℝ} (h : (G + (t : ℂ) • K).PosDef)
    (n : Low m → ℂ) (j : Fin (m + 1)) :
    HasDerivAt (fun s : ℝ => logMinor (G + (s : ℂ) • K) n j) (logMinorDer (G + (t : ℂ) • K) K n j) t := by sorry
