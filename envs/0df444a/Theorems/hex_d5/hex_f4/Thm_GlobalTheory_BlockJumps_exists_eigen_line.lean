-- Prove2me | Theorems.hex_d5.hex_f4.Thm_GlobalTheory_BlockJumps_exists_eigen_line
-- name    : GlobalTheory.BlockJumps.exists_eigen_line
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:16:07.369927+00:00
-- url     : https://prove2.me/theorems/d5f402df-9f1d-5a7e-9601-533f7a0813b2
-- title:
--   Block Jumps: exists eigen line
-- statement:
--   The Block Jumps construction uses the exists eigen line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsJumpMultiset.lean#L17-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsJumpMultiset.lean#L17-L55

import Mathlib
import Definitions.hex_c6.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockJumpCount
import Definitions.hex_e1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankAddOfBiprod
import Definitions.hex_44.hex_f1.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_SecondTwistCrystallineSmallOfJumpsOfCrys
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_d5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDRAndDdRLeFilZeroOfTwist
import Definitions.hex_c5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteJumpsInfFiltration
import Definitions.hex_15.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsJumpMultiset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockJumps
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Module TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke.BlockJumpCount GlobalTheory.HTW.SumJumps GlobalTheory.Cmp.SmallJumps
open ReciprocityTheory.Gal (cycZ)

theorem GlobalTheory.BlockJumps.exists_eigen_line {Qp K LL : Type} [Field Qp] [Field K] [Field LL] [Algebra Qp K] [Algebra Qp LL]
    [FiniteDimensional Qp K] [Algebra.IsSeparable Qp K] (τ : K →ₐ[Qp] LL) :
    ∃ u : LL ⊗[Qp] K, u ≠ 0 ∧
      ∀ y, (∀ c : K, ((1 : LL) ⊗ₜ[Qp] c) * y = τ c • y) ↔ y ∈ Submodule.span LL {u} := by sorry
