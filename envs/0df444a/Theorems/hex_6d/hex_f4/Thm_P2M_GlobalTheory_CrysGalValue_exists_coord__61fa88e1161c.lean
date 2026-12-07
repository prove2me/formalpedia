-- Prove2me | Theorems.hex_6d.hex_f4.Thm_P2M_GlobalTheory_CrysGalValue_exists_coord__61fa88e1161c
-- name    : P2M_GlobalTheory_CrysGalValue_exists_coord__61fa88e1161c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:17:56.658293+00:00
-- url     : https://prove2.me/theorems/6df4f095-e0c0-5799-ae34-d2f85b7989ab
-- title:
--   P2 M Global Theory Crys Gal Value exists coord  61fa88e1161c: P2 M Global Theory Crys Gal Value exists coord  61fa88e1161c
-- statement:
--   The P2 M Global Theory Crys Gal Value exists coord  61fa88e1161c construction uses the P2 M Global Theory Crys Gal Value exists coord  61fa88e1161c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisMatrixEqCrystalChangeOfBasisValue.lean#L141-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisMatrixEqCrystalChangeOfBasisValue.lean#L141-L154

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
import Definitions.hex_57.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisMatrixEqCrystalChangeOfBasisValue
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
open GlobalTheory GlobalTheory.CrysGalValue
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  {t : Wq l a →ₐ[ℤ_[l]] O} {ϖ : PiSys l e} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] {P : PhiMod O K l e a ι} {T : LocLat G ℚ_[l] K O}

theorem P2M_GlobalTheory_CrysGalValue_exists_coord__61fa88e1161c {A B M N O R S ι : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N] {f : A →+* B} {u : M →ₛₗ[f] N} [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S] [DecidableEq ι] (h : SemiBC u) (π : R →ₐ[O] S) (hπ : Function.Injective π)
    (ν : B → R) (J : N →+ (ι → S)) (hJ : ∀ (b : B) y, J (b • y) = π (ν b) • J y)
    (h0 : ∀ x, ∃ c : ι → R, (fun k => π (c k)) = J (u x)) :
    ∃ κ : N →+ (ι → R), (∀ y, (fun k => π (κ y k)) = J y) ∧ (∀ (b : B) y, κ (b • y) = ν b • κ y) ∧
      (∀ (o : O) y z, J z = o • J y → κ z = o • κ y) ∧ ∀ j y, J y = Pi.single j 1 → κ y = Pi.single j 1 := by sorry

alias «GlobalTheory».«CrysGalValue».«exists_coord'» := P2M_GlobalTheory_CrysGalValue_exists_coord__61fa88e1161c
