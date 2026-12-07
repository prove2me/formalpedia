-- Prove2me | Theorems.hex_d0.hex_87.Thm_GlobalTheory_SeedExists_exists_seed
-- name    : GlobalTheory.SeedExists.exists_seed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:08:11.152843+00:00
-- url     : https://prove2.me/theorems/d0873d9c-d9a6-5762-888c-2025efbe2ce5
-- title:
--   Seed Exists: exists seed
-- statement:
--   The Seed Exists construction uses the exists seed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCrystallineLatticePeriodsOnDisc.lean#L22-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCrystallineLatticePeriodsOnDisc.lean#L22-L45

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_01.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeBasisSpanInvariantsStatement
import Definitions.hex_02.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvertibleInvariantPeriodMatrixBcrisStatement
import Definitions.hex_93.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingCoreCrystallineDeRhamInvariantsStatement
import Definitions.hex_73.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusMatrixCrystallineModuleOverWittStatement
import Definitions.hex_59.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisPeriodMatrixOverAcrisStatement
import Definitions.hex_f1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrysLatticeBasisMemSumDeRhamFiltrationStatement
import Definitions.hex_0f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBdRPlusLatticeGeneratorsDdRStatement
import Definitions.hex_b2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsModificationOfFiltrationStatement
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeDiscPeriodDataOfAcrisPeriodsStatement
import Definitions.hex_21.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallineLatticePeriodsOnDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.SeedExists

theorem GlobalTheory.SeedExists.exists_seed : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l), bk.IsPer τ →
    ∀ (P : LocPrime l) (AI : LocAinf l P), IsStd P AI → ∀ (V : Type) [AddCommGroup V] [Module ℚ_[l] V]
    [Module ℤ_[l] V] [IsScalarTower ℤ_[l] ℚ_[l] V] [FiniteDimensional ℚ_[l] V] [TopologicalSpace V]
    [IsModuleTopology ℚ_[l] V] (ρ : Representation ℚ_[l] ↥(GK K) V) (L : Lattice (O := ℤ_[l]) ρ),
    (∀ x, Continuous fun g => ρ g x) → IsCrys (P.PD K) ρ → ∀ (d : ℕ) (b : Module.Basis (Fin d) ℤ_[l] ↥L.T),
    Nonempty (Seed bk d (fun g => LinearMap.toMatrix b b (actT L g)) τ) := by sorry
