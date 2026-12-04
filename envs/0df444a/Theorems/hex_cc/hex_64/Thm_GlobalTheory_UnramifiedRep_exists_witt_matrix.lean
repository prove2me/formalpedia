-- Prove2me | Theorems.hex_cc.hex_64.Thm_GlobalTheory_UnramifiedRep_exists_witt_matrix
-- name    : GlobalTheory.UnramifiedRep.exists_witt_matrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:25:52.938332+00:00
-- url     : https://prove2.me/theorems/cc642137-9119-5a78-bf42-01de195edb38
-- title:
--   Unramified Rep: exists witt matrix
-- statement:
--   The Unramified Rep construction uses the exists witt matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedIsCrysAndJumpEqZero.lean#L95-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedIsCrysAndJumpEqZero.lean#L95-L164

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_b7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisOfSubmodule
import Definitions.hex_f3.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Hilbert90MatrixCoboundaryCharPFiniteLevelStatement
import Definitions.hex_52.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittVectorTraceOneFiniteLevelStatement
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantMatrixLiftOfAdicCompleteStatement
import Definitions.hex_92.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysOfSplitStatement
import Definitions.hex_a6.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDataComparisonStatement
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIsCrysAndJumpEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct GlobalTheory.UnramifiedCrys GlobalTheory.Cyc
open scoped Topology
open GlobalTheory GlobalTheory.UnramifiedRep
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] {R : Type} [CommRing R] (ρ : G →* (R ≃+* R))
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsDomain R] [CharP R p]
variable [PerfectRing R p]

theorem GlobalTheory.UnramifiedRep.exists_witt_matrix
    (hopen : ∀ (y : R) (m : ℕ), 0 < m → y ^ p ^ m = y → ∀ᶠ g in 𝓝 (1 : G), ρ g y = y)
    {r : ℕ} (M : G →* Matrix (Fin r) (Fin r) ℤ_[p]) (hM : Continuous M)
    (hJ : ∀ g, (∀ m, 0 < m → g ∈ fixer ρ p m) → M g = 1) :
    ∃ W : Matrix (Fin r) (Fin r) (WittVector p R), IsUnit W.det ∧
      ∀ g, (M g).map (zlW p R) * W.map (WittVector.map (ρ g).toRingHom) = W := by sorry
