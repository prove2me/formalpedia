-- Prove2me | Theorems.hex_64.hex_6c.Thm_Formalism_L2_Th1_B_An2_norm_transport
-- name    : Formalism.L2.Th1.B.An2.norm_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:09:35.386943+00:00
-- url     : https://prove2.me/theorems/646c6644-aa30-4821-afc3-eeec80268a5d
-- title:
--   An2: norm transport
-- statement:
--   The An2 construction uses the norm transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/Th0TwoAnalyticOf.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/Th0TwoAnalyticOf.lean#L19-L23

import Definitions.hex_42.hex_3d.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_Th0FromPhPrime
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_13.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_BridgeTwoMore
import Definitions.hex_b7.hex_4c.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalI
import Definitions.hex_74.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementJ
import Definitions.hex_1a.hex_ac.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_Th0TwoAnalyticOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.An2
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq)
open Formalism.G (unitBall)
open Formalism.L2.Th1.F (MulStable IsKerReps taylor0 pSeries)
open Formalism.L2.Th1.E (Unif ptW inW px py IntCurve OneUnit)
open Formalism.L2.Th1.A (fgl iSer logSer expSer wpReg g₂ g₃ IntModel xS)

theorem Formalism.L2.Th1.B.An2.norm_transport (ι : ℂ ≃+* ℂ_[2]) (α : ℂ) (n : ℕ) (h : ((n : ℝ) + 1) = Complex.normSq α) :
    ι α * ι (conj α) = (n : ℂ_[2]) + 1 := by sorry
