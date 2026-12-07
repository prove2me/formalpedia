-- Prove2me | Theorems.hex_8f.hex_ee.Thm_GlobalTheory_BKGal_HatVal_TWincl_TWincl
-- name    : GlobalTheory.BKGal.HatVal.TWincl_TWincl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:22:21.36327+00:00
-- url     : https://prove2.me/theorems/8fee3863-3d93-59bf-b254-0d962448f492
-- title:
--   Hat Val: TWincl TWincl
-- statement:
--   The Hat Val construction uses the TWincl TWincl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinHatValueMemFilZero.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinHatValueMemFilZero.lean#L35-L41

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InclLSmulCoord
import Definitions.hex_70.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BdRpToBdR
import Definitions.hex_7c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanFiltrationZeroOfIntegralTensorLatticeStatement
import Definitions.hex_1a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImageDeRhamEqEisensteinPowMulOfComponentsStatement
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordEPowBasisStatement
import Definitions.hex_d1.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinPowSmulValueEqSumBasisStatement
import Definitions.hex_ce.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinValueMulEisensteinPowEqSumStatement
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_0f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinHatValueMemFilZero
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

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
open GlobalTheory.BKGal.HatVal
open scoped GlobalTheory.BKGal.HatVal
noncomputable section
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.HatVal
variable {l : ℕ} [Fact l.Prime] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [NormedField K] [NormedAlgebra ℚ_[l] K] [Algebra O K] {G : Type} [Group G] [TopologicalSpace G]

theorem GlobalTheory.BKGal.HatVal.TWincl_TWincl {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] [Algebra O R] [Algebra O R']
    [Algebra O R''] (f : R →ₐ[O] R') (g : R' →ₐ[O] R'') (T : LocLat G ℚ_[l] K O) (z : TW R T) :
    TWincl g T (TWincl f T z) = TWincl (g.comp f) T z := by sorry
