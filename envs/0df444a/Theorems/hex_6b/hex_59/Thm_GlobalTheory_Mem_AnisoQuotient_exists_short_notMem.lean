-- Prove2me | Theorems.hex_6b.hex_59.Thm_GlobalTheory_Mem_AnisoQuotient_exists_short_notMem
-- name    : GlobalTheory.Mem.AnisoQuotient.exists_short_notMem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:12:59.327573+00:00
-- url     : https://prove2.me/theorems/6b592b62-1597-55af-808b-2daa8d346b23
-- title:
--   Aniso Quotient: exists short not Mem
-- statement:
--   The Aniso Quotient construction uses the exists short not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundedUnitary.lean#L14-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundedUnitary.lean#L14-L78

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AnisoQuotient

theorem GlobalTheory.Mem.AnisoQuotient.exists_short_notMem {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Finite ι]
    (b : Module.Basis ι ℝ X) {c : ℝ} (hc : 0 < c) :
    ∃ R : ℝ, ∀ T : X →ₗ[ℝ] X, |LinearMap.det T| = 1 →
      (∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → c ≤ ‖T x‖) →
      ∀ W : Submodule ℝ X, W ≠ ⊤ → ∃ x ∈ Submodule.span ℤ (Set.range b), x ∉ W ∧ ‖T x‖ ≤ R := by sorry
