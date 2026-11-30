-- Prove2me | Theorems.hex_50.hex_53.Thm_GroundTheory_Automorphic_GodementJacquet_exists_blockB_eq_smul
-- name    : GroundTheory.Automorphic.GodementJacquet.exists_blockB_eq_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:25:49.202108+00:00
-- url     : https://prove2.me/theorems/50534aa6-49cd-52d4-a46a-3cd36c7cc3c9
-- title:
--   Godement Jacquet: exists block B eq smul
-- statement:
--   The Godement Jacquet construction uses the exists block B eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L384-L533
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L384-L533

import Mathlib
import Definitions.hex_2e.hex_c4.Def_GroundTheory_AutomorphicForms_GL2_GJFEHeightsilinear
import Definitions.hex_70.hex_91.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
variable [MeasurableSpace F] [BorelSpace F] [NeZero m]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [TotallyDisconnectedSpace H]
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GL (Fin m) F × H) W}

theorem GroundTheory.Automorphic.GodementJacquet.exists_blockB_eq_smul (hσ : IsAdmissible σ) [σ.IsIrreducible] {α : ℂ} (hα0 : α ≠ 0)
    (hα : ∀ v, σ (centralUnif F m, 1) v = α • v)
    (hsupp : ∀ v : W, ∀ ℓ ∈ smoothVectors (Representation.dual σ),
      ∃ C : Set (GL (Fin m) F), IsCompact C ∧
        ∀ g, ℓ (σ (g, 1) v) ≠ 0 → ∃ j : ℤ, centralUnif F m ^ j * g ∈ C)
    (μ : Measure (GL (Fin m) F)) [μ.IsHaarMeasure] {ψ : AddChar F Circle} (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) {s : ℂ} (hs : ‖α * qs F s ^ m‖ < 1)
    (hs' : ((LocalField.residueCard F : ℝ) ^ m) ^ (-(m : ℤ)) < ‖α * qs F s ^ m‖)
    {K : Subgroup (GL (Fin m) F)} (hKc : IsCompact (K : Set (GL (Fin m) F)))
    (hKo : IsOpen (K : Set (GL (Fin m) F))) (hKint : K ≤ integralGL F m)
    {K' : Subgroup H} (hK'c : IsCompact (K' : Set H)) (hK'o : IsOpen (K' : Set H)) :
    ∃ c : ℂ, ∀ Φ : Matrix (Fin m) (Fin m) F → ℂ, IsSchwartzBruhat Φ →
      ∀ u ∈ fixedVectors σ (K.prod K'), ∀ ℓ ∈ smoothVectors (Representation.dual σ),
        μ.real (K : Set (GL (Fin m) F)) * blockB μ σ (localMatrixFourier ψ Φ) u ℓ s =
          c * blockA μ σ Φ u ℓ s := by sorry
