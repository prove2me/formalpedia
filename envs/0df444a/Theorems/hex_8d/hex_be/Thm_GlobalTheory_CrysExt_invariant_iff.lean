-- Prove2me | Theorems.hex_8d.hex_be.Thm_GlobalTheory_CrysExt_invariant_iff
-- name    : GlobalTheory.CrysExt.invariant_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:21:43.800161+00:00
-- url     : https://prove2.me/theorems/8dbece13-a8ed-51d9-a6bd-98e181691a89
-- title:
--   Crys Ext: invariant iff
-- statement:
--   The Crys Ext construction uses the invariant iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCrystallineIffMemH1f.lean#L35-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCrystallineIffMemH1f.lean#L35-L74

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_1b.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CrystallineExtensions
import Definitions.hex_af.hex_1c.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_JumpMultiplicityDual
import Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodDataDeRhamAdmissible
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_9f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineIffMemH1f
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
open GlobalTheory GlobalTheory.CrysExt
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.N TensorProduct Module GlobalTheory.IndefiniteRowSideFullHecke.CrystallineExtensions
variable {G Qp F R LL : Type} [Field Qp] [Field F] [Algebra Qp F] [CommRing R] [Algebra Qp R] [Algebra F R]
  [IsScalarTower Qp F R] [Field LL] [Algebra Qp LL]

theorem GlobalTheory.CrysExt.invariant_iff [FiniteDimensional Qp LL] (act : G → (R ≃ₐ[F] R))
    (hinv : ∀ b : R, (∀ g, act g b = b) → ∃ c : F, algebraMap F R c = b) (x : LL ⊗[Qp] R) :
    (∀ g, AlgebraTensorModule.map (LinearMap.id : LL →ₗ[LL] LL)
      (((act g).toAlgHom.toLinearMap).restrictScalars Qp) x = x) ↔ x ∈ LinearMap.range (incl Qp F R LL) := by sorry
