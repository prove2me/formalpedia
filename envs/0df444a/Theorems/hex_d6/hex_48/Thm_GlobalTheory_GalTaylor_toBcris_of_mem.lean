-- Prove2me | Theorems.hex_d6.hex_48.Thm_GlobalTheory_GalTaylor_toBcris_of_mem
-- name    : GlobalTheory.GalTaylor.toBcris_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:16:41.70479+00:00
-- url     : https://prove2.me/theorems/d648f957-8680-52c9-9a35-f10b0ec3bc13
-- title:
--   Gal Taylor: to Bcris of mem
-- statement:
--   The Gal Taylor construction uses the to Bcris of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowGaloisSubOneMemTensorAcrisImage.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowGaloisSubOneMemTensorAcrisImage.lean#L45-L49

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensorStatement
import Definitions.hex_f5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowGaloisSubOneMemTensorAcrisImage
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
open GlobalTheory GlobalTheory.GalTaylor
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.GalTaylor.toBcris_of_mem (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) (P : PhiMod O K l e a ι) {m : Vec K a ι}
    (h : m ∈ P.MM) (h' : m ∈ P.MMl) (k : ι) :
    toBcris t ϖ P ⟨m, h'⟩ k = toOB l O (toCris t ϖ P ⟨m, h⟩ k) := by sorry
