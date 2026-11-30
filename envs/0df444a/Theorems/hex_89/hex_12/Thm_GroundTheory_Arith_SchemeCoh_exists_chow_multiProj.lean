-- Prove2me | Theorems.hex_89.hex_12.Thm_GroundTheory_Arith_SchemeCoh_exists_chow_multiProj
-- name    : GroundTheory.Arith.SchemeCoh.exists_chow_multiProj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:43:43.500586+00:00
-- url     : https://prove2.me/theorems/891298e2-59c4-56f8-9be7-24f49f80125b
-- title:
--   Scheme Coh: exists chow multi Proj
-- statement:
--   The Scheme Coh construction uses the exists chow multi Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowMulti.lean#L14-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowMulti.lean#L14-L59

import Mathlib
import Definitions.hex_1a.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowGraph
import Definitions.hex_5d.hex_67.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowLocal
import Definitions.hex_38.hex_68.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowMulti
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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
universe u
noncomputable section

theorem GroundTheory.Arith.SchemeCoh.exists_chow_multiProj {A : Type u} [CommRing A] [IsNoetherianRing A] (X : Scheme.{u})
    [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] [IrreducibleSpace X] :
    ∃ (k : ℕ) (n : Fin (k + 1) → ℕ) (X' : Scheme.{u}) (q : X' ⟶ ProjSpace.MP A k n)
      (π : X' ⟶ X) (U : X.Opens), IsClosedImmersion q ∧
      q ≫ ProjSpace.mpStr A k n = π ≫ (X ↘ Spec (.of A)) ∧ genericPoint X ∈ U ∧
      IsIso (π ∣_ U) := by sorry
