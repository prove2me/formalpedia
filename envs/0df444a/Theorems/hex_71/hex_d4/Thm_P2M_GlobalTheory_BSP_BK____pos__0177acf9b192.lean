-- Prove2me | Theorems.hex_71.hex_d4.Thm_P2M_GlobalTheory_BSP_BK____pos__0177acf9b192
-- name    : P2M_GlobalTheory_BSP_BK____pos__0177acf9b192
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:42:58.984837+00:00
-- url     : https://prove2.me/theorems/71d46986-f6fd-519f-942c-023b04ba44cd
-- title:
--   P2 M Global Theory BSP BK    pos  0177acf9b192: P2 M Global Theory BSP BK    pos  0177acf9b192
-- statement:
--   The P2 M Global Theory BSP BK    pos  0177acf9b192 construction uses the P2 M Global Theory BSP BK    pos  0177acf9b192 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBoundedPeriodsDiscAinf.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBoundedPeriodsDiscAinf.lean#L18-L19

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

theorem P2M_GlobalTheory_BSP_BK____pos__0177acf9b192 {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K) : 0 < bk.ρ₀ := by sorry

alias «GlobalTheory».«BSP».«BK».«ρ₀_pos'» := P2M_GlobalTheory_BSP_BK____pos__0177acf9b192
