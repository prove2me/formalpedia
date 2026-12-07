-- Prove2me | Theorems.hex_d8.hex_32.Thm_GlobalTheory_BSP_equivariant_matrix_over_bk
-- name    : GlobalTheory.BSP.equivariant_matrix_over_bk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:56:48.292548+00:00
-- url     : https://prove2.me/theorems/d8329b0f-d059-5e2c-b4ba-2430e2d49702
-- title:
--   BSP: equivariant matrix over bk
-- statement:
--   The BSP construction uses the equivariant matrix over bk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EquivariantLatticeMatrixOverBreuilKisin.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EquivariantLatticeMatrixOverBreuilKisin.lean#L13-L20

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_cc.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratPeriodMatrixExistsFixedFrobeniusSolutionStatement
import Definitions.hex_8c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EquivariantPhiModuleMatrixMemOEStatement
import Definitions.hex_26.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAinfLiftPeriodPowSmulIntertwinerStatement
import Definitions.hex_48.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesLiftOfPeriodPowSmulIntegralMatrStatement
import Definitions.hex_ba.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinFrobeniusPeriodStatement
import Definitions.hex_e4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EquivariantLatticeMatrixOverBreuilKisin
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

theorem GlobalTheory.BSP.equivariant_matrix_over_bk : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (d d' : ℕ) (S : Strat bk d) (S' : Strat bk d') (ρ : ↥(GK K) → Matrix (Fin d) (Fin d) ℤ_[l]) (ρ' : ↥(GK K) → Matrix (Fin d') (Fin d') ℤ_[l]) (T : Matrix (Fin d) (Fin d) (WCb l)) (T' : Matrix (Fin d') (Fin d') (WCb l)), MReal S ρ T → MReal S' ρ' T' → ∀ f : Matrix (Fin d') (Fin d) ℤ_[l], (∀ g, f * ρ g = ρ' g * f) → ∃ Y : Matrix (Fin d') (Fin d) bk.S, T' * Y.map bk.evW = zW f * T := by sorry
