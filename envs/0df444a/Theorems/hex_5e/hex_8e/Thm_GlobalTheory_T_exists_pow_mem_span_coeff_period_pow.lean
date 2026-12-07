-- Prove2me | Theorems.hex_5e.hex_8e.Thm_GlobalTheory_T_exists_pow_mem_span_coeff_period_pow
-- name    : GlobalTheory.T.exists_pow_mem_span_coeff_period_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:45:39.419319+00:00
-- url     : https://prove2.me/theorems/5e8e1de9-c6dc-5419-b3eb-0bb0075a9c32
-- title:
--   T: exists pow mem span coeff period pow
-- statement:
--   The T construction uses the exists pow mem span coeff period pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowMemSpanCoeffPeriodPowStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowMemSpanCoeffPeriodPowStatement.lean#L9-L10

import Mathlib
import Definitions.hex_c0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMemSpanCoeffPeriodPow
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_1e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMemSpanCoeffPeriodPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_pow_mem_span_coeff_period_pow : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l), bk.IsPer τ → ∀ (ι : Type) (TB : TopBasis bk.ev bk.J ι) (M : ℕ), ∃ r : ℕ, (l : bk.S) ^ r ∈ Ideal.span (Set.range fun i => TB.c i (τ ^ M)) := by sorry
