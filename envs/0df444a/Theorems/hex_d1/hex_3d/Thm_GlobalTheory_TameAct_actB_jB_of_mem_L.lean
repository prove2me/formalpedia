-- Prove2me | Theorems.hex_d1.hex_3d.Thm_GlobalTheory_TameAct_actB_jB_of_mem_L
-- name    : GlobalTheory.TameAct.actB_jB_of_mem_L
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:48:19.681478+00:00
-- url     : https://prove2.me/theorems/d13d6b49-43d5-5610-97a7-451302212578
-- title:
--   Tame Act: act B j B of mem L
-- statement:
--   The Tame Act construction uses the act B j B of mem L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KisinInfGaloisActsThroughDescentDatum.lean#L160-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KisinInfGaloisActsThroughDescentDatum.lean#L160-L212

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_85.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeExponentsAinfComparisonStatement
import Definitions.hex_c9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerSubOneAinfPropertiesCompatibleRootsStatement
import Definitions.hex_8a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KisinInfGaloisActsThroughDescentDatum
import Theorems.hex_24.hex_09.Thm_GlobalTheory_ExpImage_Lifts_act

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
open GlobalTheory GlobalTheory.TameAct
variable {l : ℕ} [hl : Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  [TameDescentExponentData K l e a] {t : Wq l a →ₐ[ℤ_[l]] O} {ϖ : PiSys l e}

theorem GlobalTheory.TameAct.actB_jB_of_mem_L {ι : Type} [Fintype ι] [DecidableEq ι] {P : PhiMod O K l e a ι}
    {T : LocLat (Gl l) ℚ_[l] K O} {I : Ident t ϖ P T} {jB : (ι → OB l O) ≃ₗ[OB l O] TW (OB l O) T}
    {Δ : Descent P} (hcmp : IsCrisCmp I jB) (hdesc : IsGalDesc (sQ l) I Δ) {g : Gl l}
    {γ : TameGal K l e a} (hc : Covers K t ϖ (sQ l g) γ) {v v' : Vec K a ι} (hv : v ∈ P.L) (hv' : v' ∈ P.L)
    (hvv : v' = Δ.act γ v) (hS : v ∈ P.MMl) (hS' : v' ∈ P.MMl) :
    actB (sQ l) T g (jB (toBcris t ϖ P ⟨v, hS⟩)) = jB (toBcris t ϖ P ⟨v', hS'⟩) := by sorry
