-- Prove2me | Theorems.hex_83.hex_31.Thm_GroundTheory_Automorphic_ArchWhittaker_lT_map_eq_zero_of_pos
-- name    : GroundTheory.Automorphic.ArchWhittaker.lT_map_eq_zero_of_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:44:14.554721+00:00
-- url     : https://prove2.me/theorems/8331ec4c-af15-5743-b410-65de99c7d3aa
-- title:
--   Arch Whittaker: l T map eq zero of pos
-- statement:
--   The Arch Whittaker construction uses the l T map eq zero of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Uniqueness.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Uniqueness.lean#L15-L36

import Mathlib
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Definitions.hex_ca.hex_38.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Uniqueness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}

theorem GroundTheory.Automorphic.ArchWhittaker.lT_map_eq_zero_of_pos (hσ : σ.IsIrreducible) {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
    {ψ : ℝ → ℂ} (hW : ∀ (x : ℝ) (w : H), IsSm σ w → lT σ l (σ (nMat x) w) = ψ x * lT σ l w)
    {k : ℤ} {u : H} (hu : IsSm σ u) (hk : u ∈ weightSpace σ k) (hu0 : u ≠ 0)
    (hWu : ∀ t, Wt σ l u t = 0) {g : FiltrationCocycleLiftCriterion}
    (hg : 0 < (((g : FiltrationCocycleLiftCriterion) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det) :
    lT σ l (σ g u) = 0 := by sorry
