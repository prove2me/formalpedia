-- Prove2me | Theorems.hex_76.hex_9e.Thm_P2M_GlobalTheory_BSP_BK____mem_Ioo_zero_one_92859c66747f
-- name    : P2M_GlobalTheory_BSP_BK____mem_Ioo_zero_one_92859c66747f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:03:51.389403+00:00
-- url     : https://prove2.me/theorems/769e67e8-0f60-54d0-a9c6-717fb4cb0cf7
-- title:
--   P2 M Global Theory BSP BK    mem Ioo zero one 92859c66747f: P2 M Global Theory BSP BK    mem Ioo zero one 92859c66747f
-- statement:
--   The P2 M Global Theory BSP BK    mem Ioo zero one 92859c66747f construction uses the P2 M Global Theory BSP BK    mem Ioo zero one 92859c66747f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineDiscPeriodModuleIsClosedLAdic.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineDiscPeriodModuleIsClosedLAdic.lean#L29-L34

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_11.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscCoefficientsTopologicallyFreeStatement
import Definitions.hex_1e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMemSpanCoeffPeriodPowStatement
import Definitions.hex_2c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineDiscPeriodModuleIsClosedLAdic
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

theorem P2M_GlobalTheory_BSP_BK____mem_Ioo_zero_one_92859c66747f {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K) : 0 < bk.ρ₀ ∧ bk.ρ₀ < 1 := by sorry

alias «GlobalTheory».«BSP».«BK».«ρ₀_mem_Ioo_zero_one» := P2M_GlobalTheory_BSP_BK____mem_Ioo_zero_one_92859c66747f
