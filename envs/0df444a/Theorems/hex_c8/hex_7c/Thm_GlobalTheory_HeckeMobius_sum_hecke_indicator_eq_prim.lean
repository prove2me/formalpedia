-- Prove2me | Theorems.hex_c8.hex_7c.Thm_GlobalTheory_HeckeMobius_sum_hecke_indicator_eq_prim
-- name    : GlobalTheory.HeckeMobius.sum_hecke_indicator_eq_prim
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:23:51.992195+00:00
-- url     : https://prove2.me/theorems/c87c5906-c2a9-5a92-902d-2ecaa25eea50
-- title:
--   Hecke Mobius: sum hecke indicator eq prim
-- statement:
--   The Hecke Mobius construction uses the sum hecke indicator eq prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumHeckeIndicatorIntegralEqPrimitive.lean#L119-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumHeckeIndicatorIntegralEqPrimitive.lean#L119-L168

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
open IsLocalRing

theorem GlobalTheory.HeckeMobius.sum_hecke_indicator_eq_prim : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [Finite (IsLocalRing.ResidueField O)] (p : O), Irreducible p → ∀ (r n : ℕ) (ι : Type) (α : ℕ → GL (Fin r) K) (R : ℕ → Finset ι) (ρ : ι → GL (Fin r) K), (∀ k ∈ Finset.Icc 1 r, Hk O p k (α k) ∧ Reps O (α k) (R k) ρ) → ∀ z : Matrix (Fin r) (Fin n) O, (1 : ℂ) + ∑ k ∈ Finset.Icc 1 r, (-1 : ℂ) ^ k * (Nat.card (IsLocalRing.ResidueField O) : ℂ) ^ (k * (k - 1) / 2) * (Nat.card {γ : ι // γ ∈ R k ∧ IntM O (((ρ γ)⁻¹).1 * z.map (algebraMap O K))} : ℂ) = ((prim (z.map (IsLocalRing.residue O)) : ℚ) : ℂ) := by sorry
