-- Prove2me | Theorems.hex_a5.hex_49.Thm_GlobalTheory_BSP_EquivOE_evW_mem
-- name    : GlobalTheory.BSP.EquivOE.evW_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:21:36.745771+00:00
-- url     : https://prove2.me/theorems/a549bd81-7f88-5102-b772-9ad0f3c3021a
-- title:
--   Equiv OE: ev W mem
-- statement:
--   The Equiv OE construction uses the ev W mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EquivariantPhiModuleMatrixMemOE.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EquivariantPhiModuleMatrixMemOE.lean#L15-L15

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_89.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantPhiSolutionMemOEStatement
import Definitions.hex_c0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralElementsUnitFactorizationStatement
import Definitions.hex_14.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EquivariantPhiModuleMatrixMemOE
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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.EquivOE
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K)

theorem GlobalTheory.BSP.EquivOE.evW_mem (s : bk.S) : bk.evW s ∈ bk.OE := by sorry
