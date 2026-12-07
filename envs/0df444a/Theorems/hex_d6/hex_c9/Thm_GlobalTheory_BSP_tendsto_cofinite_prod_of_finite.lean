-- Prove2me | Theorems.hex_d6.hex_c9.Thm_GlobalTheory_BSP_tendsto_cofinite_prod_of_finite
-- name    : GlobalTheory.BSP.tendsto_cofinite_prod_of_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:43:14.957475+00:00
-- url     : https://prove2.me/theorems/d6c9ca4c-1bac-568a-b4f8-25fb00437221
-- title:
--   BSP: tendsto cofinite prod of finite
-- statement:
--   The BSP construction uses the tendsto cofinite prod of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBoundedPeriodsDiscAinf.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBoundedPeriodsDiscAinf.lean#L25-L33

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_11.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscCoefficientsTopologicallyFreeStatement
import Definitions.hex_c3.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBoundedOfPhiEquationDiscStatement
import Definitions.hex_d0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeedCoeffRecurrenceStatement
import Definitions.hex_46.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBoundedPeriodsDiscAinf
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
open GlobalTheory GlobalTheory.BSP

theorem GlobalTheory.BSP.tendsto_cofinite_prod_of_finite {ι α E : Type} [Finite α] [TopologicalSpace E] {x : E}
    (f : ι × α → E) (h : ∀ a, Filter.Tendsto (fun i => f (i, a)) Filter.cofinite (nhds x)) :
    Filter.Tendsto f Filter.cofinite (nhds x) := by sorry
