-- Prove2me | Theorems.hex_54.hex_7e.Thm_GlobalTheory_T_nonempty_discPeriodAinfBasisData_of_isPer
-- name    : GlobalTheory.T.nonempty_discPeriodAinfBasisData_of_isPer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:19:39.289469+00:00
-- url     : https://prove2.me/theorems/547ecbf6-2569-5cd9-a2a4-50c7c8e9d1f6
-- title:
--   T: nonempty disc Period Ainf Basis Data of is Per
-- statement:
--   The T construction uses the nonempty disc Period Ainf Basis Data of is Per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyDiscPeriodAinfBasisDataOfIsPerStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyDiscPeriodAinfBasisDataOfIsPerStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e3.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyDiscPeriodAinfBasisDataOfIsPer
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyDiscPeriodAinfBasisDataOfIsPerStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonempty_discPeriodAinfBasisData_of_isPer : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l), bk.IsPer τ → ∀ (d : ℕ) (ρ : ↥(GK K) → Matrix (Fin d) (Fin d) ℤ_[l]), (∀ g, IsUnit (ρ g)) → ∀ s : Seed bk d ρ τ, Nonempty (Height s) := by sorry
