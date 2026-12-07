-- Prove2me | Theorems.hex_b0.hex_71.Thm_GlobalTheory_GKinfStable_kappa_act
-- name    : GlobalTheory.GKinfStable.kappa_act
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:26:59.816109+00:00
-- url     : https://prove2.me/theorems/b071437f-8dc4-5c82-b3c4-7c3b9d66db81
-- title:
--   GKinf Stable: kappa act
-- statement:
--   The GKinf Stable construction uses the kappa act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KummerTowerGaloisPreservesBreuilKisinModule.lean#L47-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KummerTowerGaloisPreservesBreuilKisinModule.lean#L47-L55

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_3d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealisesEtaleFCrystalPullbackGaloisStatement
import Definitions.hex_bb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismGaloisLiftIsPrismHomStatement
import Definitions.hex_77.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoversTameActsRingEndoWittPowerSeriesStatement
import Definitions.hex_a7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KummerTowerGaloisPreservesBreuilKisinModule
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
noncomputable section
open GlobalTheory GlobalTheory.GKinfStable
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.GKinfStable.kappa_act {LL : FinExt l} (T : QLat LL) (g : Gl l) (z : letI := zlLat T; WCb l ⊗[ℤ_[l]] ↥T.L.T) :
    letI := zlLat T
    TWact (galOW (↥(OL LL)) (sQ l g)) T g (kappa T z) =
      kappa T (TensorProduct.map (galW l (sQ l g)).toLinearMap (actZ T g) z) := by sorry
