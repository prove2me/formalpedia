-- Prove2me | Theorems.hex_76.hex_8e.Thm_GlobalTheory_T_exists_geometric_point_algebraic
-- name    : GlobalTheory.T.exists_geometric_point_algebraic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:20:47.086101+00:00
-- url     : https://prove2.me/theorems/768ed5c9-26bf-4388-a4c2-9e7ab1362135
-- title:
--   T: exists geometric point algebraic
-- statement:
--   The T construction uses the exists geometric point algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGeometricPointAlgebraicStatement.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGeometricPointAlgebraicStatement.lean#L8-L12

import Mathlib
import Definitions.hex_c7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeometricPointAlgebraic
import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_15.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeometricPointAlgebraicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_geometric_point_algebraic : ∀ {A : Type} [CommRing A] {B : Scheme.{0}} (f : Sp A ⟶ B) [LocallyOfFiniteType f] (x : Sp A) (K' : Type) [Field K']
    [IsAlgClosed K'] (ι : B.residueField (f x) →+* K'),
    ∃ ψ₁ : A →+* K', spMap ψ₁ ≫ f = spMap ι ≫ B.fromSpecResidueField (f x) ∧
      ∀ r, @IsAlgebraic (B.residueField (f x)) K' _ _ ι.toAlgebra (ψ₁ r) := by sorry
