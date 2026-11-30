-- Prove2me | Theorems.hex_a7.hex_45.Thm_P2M_GroundTheory_Arith_SchemeCoh_H___naturality_5bd251632428
-- name    : P2M_GroundTheory_Arith_SchemeCoh_H___naturality_5bd251632428
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:02:29.888685+00:00
-- url     : https://prove2.me/theorems/a7453dd0-3db4-525a-ba8b-a48427b0f571
-- title:
--   P2 M Ground Theory Arith Scheme Coh H   naturality 5bd251632428: P2 M Ground Theory Arith Scheme Coh H   naturality 5bd251632428
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh H   naturality 5bd251632428 construction uses the P2 M Ground Theory Arith Scheme Coh H   naturality 5bd251632428 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechNaturality/CechFunctor.lean#L131-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechNaturality/CechFunctor.lean#L131-L135

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
noncomputable section
open CategoryTheory Opposite TopologicalSpace Limits Abelian AlgebraicGeometry
universe w w' u
variable {X : TopCat.{u}} {ι : Type w} (U : ι → Opens X)
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  {S S' : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  (hS : S.ShortExact) (hS' : S'.ShortExact) (α : S ⟶ S')

theorem P2M_GroundTheory_Arith_SchemeCoh_H___naturality_5bd251632428 (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (x : Sheaf.H.{w'} S.X₃ n₀) :
    H.δ hS' n₀ n₁ h (Sheaf.H.map α.τ₃ n₀ x) = Sheaf.H.map α.τ₁ n₁ (H.δ hS n₀ n₁ h x) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«H».«δ_naturality» := P2M_GroundTheory_Arith_SchemeCoh_H___naturality_5bd251632428
