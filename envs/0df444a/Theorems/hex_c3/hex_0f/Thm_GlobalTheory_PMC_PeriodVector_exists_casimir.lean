-- Prove2me | Theorems.hex_c3.hex_0f.Thm_GlobalTheory_PMC_PeriodVector_exists_casimir
-- name    : GlobalTheory.PMC.PeriodVector.exists_casimir
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:48:21.848005+00:00
-- url     : https://prove2.me/theorems/c30f3788-180b-5e19-ab57-6874f1d44584
-- title:
--   Period Vector: exists casimir
-- statement:
--   The Period Vector construction uses the exists casimir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LubinTatePeriodFiltrationExact.lean#L12-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LubinTatePeriodFiltrationExact.lean#L12-L46

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_d7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LubinTatePeriodFiltrationExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK
open GlobalTheory GlobalTheory.PMC GlobalTheory.PMC.PeriodVector

theorem GlobalTheory.PMC.PeriodVector.exists_casimir (F K : Type) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] :
    ∃ (n : ℕ) (b d : Fin n → K), (∑ j, Algebra.trace F K (d j) • b j = 1) ∧
      ∀ (M : Type) [AddCommGroup M] [Module F M] (β : K →ₗ[F] K →ₗ[F] M) (c : K),
        ∑ j, β (c * b j) (d j) = ∑ j, β (b j) (c * d j) := by sorry
