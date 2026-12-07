-- Prove2me | Theorems.hex_55.hex_5a.Thm_GlobalTheory_BKExact_isExactTriple_of_isSESLat_gen
-- name    : GlobalTheory.BKExact.isExactTriple_of_isSESLat_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:05:05.673172+00:00
-- url     : https://prove2.me/theorems/555a337a-d967-5b81-bf63-8bbe615f7d48
-- title:
--   BKExact: is Exact Triple of is SESLat gen
-- statement:
--   The BKExact construction uses the is Exact Triple of is SESLat gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsExactTripleBreuilKisinOfShortExactLattices.lean#L71-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsExactTripleBreuilKisinOfShortExactLattices.lean#L71-L198

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_b2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthCokerOfSurjectiveModUniformizerStatement
import Definitions.hex_d1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitCoeffWittTiltRelationStatement
import Definitions.hex_6d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiModuleHomShortExactSplitWittTiltStatement
import Definitions.hex_75.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameSettingGroupActionCompatStatement
import Definitions.hex_1c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsExactTripleBreuilKisinOfShortExactLattices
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
open GlobalTheory GlobalTheory.BKExact

theorem GlobalTheory.BKExact.isExactTriple_of_isSESLat_gen {l : ℕ} [Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e] {O K : Type} [CommRing O]
    [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] [TameDescentExponentData K l e a]
    (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) {G : Type} [Group G] [TopologicalSpace G]
    {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    {P₀ : PhiMod O K l e a ι} {P₁ : PhiMod O K l e a κ} {P₂ : PhiMod O K l e a μ}
    {T₀ T₁ T₂ : LocLat G ℚ_[l] K O} {I₀ : Ident t ϖ P₀ T₀} {I₁ : Ident t ϖ P₁ T₁} {I₂ : Ident t ϖ P₂ T₂}
    {f : LatHom T₀.L T₁.L} {g : LatHom T₁.L T₂.L} {F : BK.Hom P₀ P₁} {H : BK.Hom P₁ P₂}
    (hS : IsSESLat (Qp := ℚ_[l]) f g) (hF : IsMapOf I₀ I₁ f F) (hH : IsMapOf I₁ I₂ g H) : IsExactTriple F H := by sorry
