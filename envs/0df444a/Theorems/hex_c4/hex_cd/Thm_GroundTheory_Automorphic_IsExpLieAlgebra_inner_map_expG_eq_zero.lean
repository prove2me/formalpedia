-- Prove2me | Theorems.hex_c4.hex_cd.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_inner_map_expG_eq_zero
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.inner_map_expG_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:16:21.903547+00:00
-- url     : https://prove2.me/theorems/c4cd2d23-298f-537e-aa84-80a94081c36b
-- title:
--   Is Exp Lie Algebra: inner map exp G eq zero
-- statement:
--   The Is Exp Lie Algebra construction uses the inner map exp G eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/Analytic.lean#L169-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/Analytic.lean#L169-L209

import Mathlib
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_df.hex_d0.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Analytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Filter Topology Polynomial
open scoped ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : BanachRep G E)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.inner_map_expG_eq_zero {ι : Type*} [Fintype ι] (bL : Module.Basis ι ℝ h.lieSubalgebra)
    (S : Submodule ℂ E) (hS : ∀ v ∈ S, h.IsSmoothVector π v)
    (hSd : ∀ X : 𝔤, ∀ v ∈ S, h.derivOp π X v ∈ S)
    (hSP : ∀ v (hv : v ∈ S), ∃ P : ℂ[X], P.Monic ∧
      aeval (h.uAction π (h.laplacianElt bL)) P ⟨v, hS v hv⟩ = 0)
    {w : E} (hw : ∀ v ∈ S, ⟪w, v⟫_ℂ = 0) {v : E} (hv : v ∈ S) (Y : 𝔤) :
    ⟪w, π (h.expG Y) v⟫_ℂ = 0 := by sorry
