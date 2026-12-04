-- Prove2me | Theorems.hex_4c.hex_a0.Thm_GlobalTheory_HeckeMobius_scal_mul_val
-- name    : GlobalTheory.HeckeMobius.scal_mul_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:37:30.562063+00:00
-- url     : https://prove2.me/theorems/4ca064b7-7cb8-55c4-bbd6-ce5b20c923a5
-- title:
--   Hecke Mobius: scal mul val
-- statement:
--   The Hecke Mobius construction uses the scal mul val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumHeckeIndicatorIntegralEqPrimitive.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumHeckeIndicatorIntegralEqPrimitive.lean#L47-L48

import Mathlib
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivOfNotLinearIndependent
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_12.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumCardSubspaces
import Definitions.hex_a0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardCosetsEqSubspacesKernelResidue
import Definitions.hex_71.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardSubspacesFinrankCongr
import Definitions.hex_08.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumHeckeIndicatorIntegralEqPrimitive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SplitHecke GlobalTheory.ExportSeries
open GlobalTheory GlobalTheory.HeckeMobius
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]

theorem GlobalTheory.HeckeMobius.scal_mul_val {n : ℕ} (a : K) (ha : a ≠ 0) (g : GL (Fin n) K) : (scal a ha * g).1 = a • g.1 := by sorry
