-- Prove2me | Theorems.hex_ce.hex_8d.Thm_GlobalTheory_GalPot_isPotential_add
-- name    : GlobalTheory.GalPot.isPotential_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:18:39.699907+00:00
-- url     : https://prove2.me/theorems/ce8d0d21-4273-5346-bbaa-83b2c4a119bd
-- title:
--   Gal Pot: is Potential add
-- statement:
--   The Gal Pot construction uses the is Potential add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusPotentialCocycleClass.lean#L68-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusPotentialCocycleClass.lean#L68-L80

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_10.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotentialPhiSub
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KisinInfGaloisActsThroughDescentDatumStatement
import Definitions.hex_b1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinBcrisComparisonFrobeniusNaturalityStatement
import Definitions.hex_8e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinMuPowSmulFrobeniusMemAinfStatement
import Definitions.hex_c9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerSubOneAinfPropertiesCompatibleRootsStatement
import Definitions.hex_f1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyMemRangeOfInvariantVectorStatement
import Definitions.hex_a6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisDecompTameCoverActionStatement
import Definitions.hex_e8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorOneInjectiveStatement
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HorizEqXiRedStatement
import Definitions.hex_61.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowSmulMemLocalLatticeStatement
import Definitions.hex_bf.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusPotentialCocycleClass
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
open GlobalTheory GlobalTheory.GalPot
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  {t : Wq l a →ₐ[ℤ_[l]] O} {ϖ : PiSys l e}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G]
variable [TameDescentExponentData K l e a] {s : G →* GQ l} {η H : ℕ} {D : BKDat O K l e a ι η H} {T : LocLat G ℚ_[l] K O}

theorem GlobalTheory.GalPot.isPotential_add (R : GalDat t ϖ s D T) {y y' : Vec K a ι} {b b' : TW (OB l O) T}
    (h : R.IsPotential y b) (h' : R.IsPotential y' b') : R.IsPotential (y + y') (b + b') := by sorry
