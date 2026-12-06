-- Prove2me | Theorems.hex_ac.hex_e5.Thm_P2M_GlobalTheory_BSP_seedRec____lt_one_b70435efdc5f
-- name    : P2M_GlobalTheory_BSP_seedRec____lt_one_b70435efdc5f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:32:54.867317+00:00
-- url     : https://prove2.me/theorems/ace5caf6-1203-5dcd-b2a8-02547fa1e46e
-- title:
--   P2 M Global Theory BSP seed Rec    lt one b70435efdc5f: P2 M Global Theory BSP seed Rec    lt one b70435efdc5f
-- statement:
--   The P2 M Global Theory BSP seed Rec    lt one b70435efdc5f construction uses the P2 M Global Theory BSP seed Rec    lt one b70435efdc5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeedCoeffRecurrenceAlt.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeedCoeffRecurrenceAlt.lean#L21-L27

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscToDiscInjectiveOfAdicBasis
import Definitions.hex_91.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinAinfDiscIsDomainNormBoundsStatement
import Definitions.hex_1e.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineDiscPeriodsFrobeniusEqMulStatement
import Definitions.hex_72.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeFrobeniusInverseMatrixStatement
import Definitions.hex_42.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeedCoeffRecurrenceAlt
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
noncomputable section
open GlobalTheory GlobalTheory.BSP
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}

theorem P2M_GlobalTheory_BSP_seedRec____lt_one_b70435efdc5f (bk : BK K) : bk.ρ₀ < 1 := by sorry

alias «GlobalTheory».«BSP».«seedRec_ρ₀_lt_one» := P2M_GlobalTheory_BSP_seedRec____lt_one_b70435efdc5f
