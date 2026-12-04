-- Prove2me | Theorems.hex_93.hex_67.Thm_GlobalTheory_HeckeMobius_hk_compl
-- name    : GlobalTheory.HeckeMobius.hk_compl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:24:07.965111+00:00
-- url     : https://prove2.me/theorems/9367cf64-d46e-59e4-9f6d-6a19638cfede
-- title:
--   Hecke Mobius: hk compl
-- statement:
--   The Hecke Mobius construction uses the hk compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumHeckeIndicatorIntegralEqPrimitive.lean#L50-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumHeckeIndicatorIntegralEqPrimitive.lean#L50-L68

import Mathlib
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivOfNotLinearIndependent
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_12.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumCardSubspaces
import Definitions.hex_a0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardCosetsEqSubspacesKernelResidue
import Definitions.hex_71.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardSubspacesFinrankCongr
import Definitions.hex_08.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumHeckeIndicatorIntegralEqPrimitive
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.HeckeMobius.hk_compl {p : O} (hp : algebraMap O K p ≠ 0) {n j : ℕ} (hj : j ≤ n) {α : GL (Fin n) K} (h : Hk O p j α) :
    Hk O p (n - j) (scal (algebraMap O K p) hp * α⁻¹) := by sorry
