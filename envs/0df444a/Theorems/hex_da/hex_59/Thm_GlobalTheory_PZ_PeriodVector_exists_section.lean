-- Prove2me | Theorems.hex_da.hex_59.Thm_GlobalTheory_PZ_PeriodVector_exists_section
-- name    : GlobalTheory.PZ.PeriodVector.exists_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:48:25.350569+00:00
-- url     : https://prove2.me/theorems/da59b11f-cbb2-5263-a8cb-c78aad7e069c
-- title:
--   Period Vector: exists section
-- statement:
--   The Period Vector construction uses the exists section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IterateFinrank.lean#L64-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IterateFinrank.lean#L64-L108

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_a8.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEmbOfFixed
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_82.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IterateFinrank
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory.BKReal GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.PeriodVector
variable {F E K B : Type} [Field F] [Field E] [Field K] [CommRing B] [Algebra F E] [Algebra F K] [Algebra E K]
  [IsScalarTower F E K] [Algebra F B] [Algebra E B] [IsScalarTower F E B]
variable (F E K B)

theorem GlobalTheory.PZ.PeriodVector.exists_section [FiniteDimensional F E] [CharZero F] :
    ∃ (Q : Type) (_ : CommRing Q) (iL : K →+* Q) (iR : B →+* Q) (sec : Q → K ⊗[F] B),
      (∀ c : E, iR (algebraMap E B c) = iL (algebraMap E K c)) ∧
      (∀ (ι : Type) [Fintype ι] (b : Module.Basis ι E K) (a : ι → B),
        ∑ i, iR (a i) * iL (b i) = 0 → ∀ i, a i = 0) ∧
      (∀ x, sec x = 0 → x = 0) ∧
      (∀ x (c : E), ((1 : K) ⊗ₜ[F] algebraMap E B c) * sec x = algebraMap E K c • sec x) ∧
      ∀ s : B →ₐ[F] B, (∀ c, s (algebraMap E B c) = algebraMap E B c) → ∃ s' : Q →+* Q,
        (∀ c, s' (iL c) = iL c) ∧ (∀ y, s' (iR y) = iR (s y)) ∧ ∀ x c, s' x = iL c * x →
          Algebra.TensorProduct.map (AlgHom.id F K) s (sec x) = c • sec x := by sorry
