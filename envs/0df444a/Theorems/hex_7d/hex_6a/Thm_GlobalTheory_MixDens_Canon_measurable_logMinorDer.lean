-- Prove2me | Theorems.hex_7d.hex_6a.Thm_GlobalTheory_MixDens_Canon_measurable_logMinorDer
-- name    : GlobalTheory.MixDens.Canon.measurable_logMinorDer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:41:43.28158+00:00
-- url     : https://prove2.me/theorems/7d6a9365-4513-516f-95e2-650b618ace72
-- title:
--   Canon: measurable log Minor Der
-- statement:
--   The Canon construction uses the measurable log Minor Der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobiDensityWeightedThetaIntegralZero.lean#L160-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobiDensityWeightedThetaIntegralZero.lean#L160-L168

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

theorem GlobalTheory.MixDens.Canon.measurable_logMinorDer (G K : Matrix (Fin m) (Fin m) ℂ) (j : Fin (m + 1)) :
    Measurable fun n => logMinorDer G K n j := by sorry
