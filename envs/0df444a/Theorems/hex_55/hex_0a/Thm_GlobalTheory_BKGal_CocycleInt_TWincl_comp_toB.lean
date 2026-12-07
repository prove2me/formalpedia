-- Prove2me | Theorems.hex_55.hex_0a.Thm_GlobalTheory_BKGal_CocycleInt_TWincl_comp_toB
-- name    : GlobalTheory.BKGal.CocycleInt.TWincl_comp_toB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:44:57.989484+00:00
-- url     : https://prove2.me/theorems/550a262c-a927-53ac-8840-209f14eaba8d
-- title:
--   Cocycle Int: TWincl comp to B
-- statement:
--   The Cocycle Int construction uses the TWincl comp to B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PotentialCocycleMemLPowLattice.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PotentialCocycleMemLPowLattice.lean#L17-L23

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_c9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerSubOneAinfPropertiesCompatibleRootsStatement
import Definitions.hex_42.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowGaloisSubOneMemTensorAcrisImageStatement
import Definitions.hex_a7.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MuPowSmulAcrisLatticeMemAcrisTensorStatement
import Definitions.hex_28.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MuPowSmulCrystallineValueMemAinfLatticeStatement
import Definitions.hex_33.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MuPowSmulActBSubMemStatement
import Definitions.hex_c5.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulMemLatticeOfAcrisBoundStatement
import Definitions.hex_b2.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentialCocycleMemLPowLattice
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
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.CocycleInt

theorem GlobalTheory.BKGal.CocycleInt.TWincl_comp_toB {l : ℕ} [Fact l.Prime] {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [NormedField K]
    [Algebra O K] [NormedAlgebra ℚ_[l] K] {T : LocLat (Gl l) ℚ_[l] K O} (z : TW (OA l O) T) :
    TWincl (toOB l O) T (TWincl (toOCr l O) T z) = TWincl (toB l O) T z := by sorry
