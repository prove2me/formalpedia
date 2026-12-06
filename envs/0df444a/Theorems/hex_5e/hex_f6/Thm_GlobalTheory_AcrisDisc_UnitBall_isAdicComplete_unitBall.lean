-- Prove2me | Theorems.hex_5e.hex_f6.Thm_GlobalTheory_AcrisDisc_UnitBall_isAdicComplete_unitBall
-- name    : GlobalTheory.AcrisDisc.UnitBall.isAdicComplete_unitBall
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:46:07.686745+00:00
-- url     : https://prove2.me/theorems/5ef6ac1d-1f4f-53d0-b710-cf2d41675d85
-- title:
--   Unit Ball: is Adic Complete unit Ball
-- statement:
--   The Unit Ball construction uses the is Adic Complete unit Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAcrisRingHomBounded.lean#L87-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAcrisRingHomBounded.lean#L87-L133

import Mathlib
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_ad.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSeedDiscNormBoundsStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_e5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisRingHomBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.AcrisDisc
variable {l : ℕ} [hl : Fact l.Prime] {A : Type} [CommRing A] {u : A} {ρ : ℝ≥0}
open GlobalTheory.AcrisDisc.UnitBall
open Filter Topology

theorem GlobalTheory.AcrisDisc.UnitBall.isAdicComplete_unitBall (hmul : ∀ y : Disc l u ρ, ‖(l : Disc l u ρ) * y‖ = (l : ℝ)⁻¹ * ‖y‖) :
    IsAdicComplete (Ideal.span {((l : ℕ) : unitBall l u ρ)}) (unitBall l u ρ) := by sorry
