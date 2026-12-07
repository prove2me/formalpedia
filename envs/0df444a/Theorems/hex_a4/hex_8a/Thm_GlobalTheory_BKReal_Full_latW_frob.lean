-- Prove2me | Theorems.hex_a4.hex_8a.Thm_GlobalTheory_BKReal_Full_latW_frob
-- name    : GlobalTheory.BKReal.Full.latW_frob
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:15:29.518268+00:00
-- url     : https://prove2.me/theorems/a48adc80-629f-5e19-a3f7-2dc92efbde76
-- title:
--   Full: lat W frob
-- statement:
--   The Full construction uses the lat W frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinFullFaithfulnessLatticeMorphism.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinFullFaithfulnessLatticeMorphism.lean#L32-L37

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFullFaithfulnessLatticeMorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.Per Matrix
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.Full
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  {t : Wq l a →ₐ[ℤ_[l]] O} {ϖ : PiSys l e}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {G : Type} [Group G] [TopologicalSpace G] {T T' : LocLat G ℚ_[l] K O}
omit [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsUltrametricDist K] [IsUnitBall O K]

theorem GlobalTheory.BKReal.Full.latW_frob (f : LatHom T.L T'.L) (y : TW (OW l O) T) :
    latW f (TWmap (frobOW l O) T y) = TWmap (frobOW l O) T' (latW f y) := by sorry
