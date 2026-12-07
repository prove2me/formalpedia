-- Prove2me | Theorems.hex_a3.hex_13.Thm_GlobalTheory_T_twistedAction_acrisTensor_sub_eventually_lpow
-- name    : GlobalTheory.T.twistedAction_acrisTensor_sub_eventually_lpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:20:09.722085+00:00
-- url     : https://prove2.me/theorems/a313c3de-656d-5d50-84b1-3829683b1ae9
-- title:
--   T: twisted Action acris Tensor sub eventually lpow
-- statement:
--   The T construction uses the twisted Action acris Tensor sub eventually lpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistedActionAcrisTensorSubEventuallyLpowStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistedActionAcrisTensorSubEventuallyLpowStatement.lean#L12-L13

import Mathlib
import Definitions.hex_13.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedActionAcrisTensorSubEventuallyLpow
import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e0.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EventuallySubMemPow
import Definitions.hex_fe.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedActionAcrisTensorSubEventuallyLpowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twistedAction_acrisTensor_sub_eventually_lpow : ∀ {l : ℕ} [Fact l.Prime] {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Field K] [Algebra ℚ_[l] K] [Algebra O K] [TopologicalSpace K] {G : Type} [Group G] [TopologicalSpace G] (s : G →* GQ l), Continuous s → ∀ (T : LocLat G ℚ_[l] K O), (∀ t ∈ T.L.T, ∀ m : ℕ, ∀ᶠ g in nhds (1 : G), ∃ t' ∈ T.L.T, T.ρ g t - t = ((l : O) ^ m) • t') → ∀ (β : TW (OCr l O) T) (m : ℕ), ∀ᶠ g in nhds (1 : G), ∃ γ : TW (OCr l O) T, TWact (galOCr O (s g)) T g β - β = ((l : O) ^ m) • γ := by sorry
