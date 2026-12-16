-- Prove2me | Theorems.hex_9b.hex_5e.Thm_GlobalTheory_T_exists_torsion_point_from_fractionAlgClosure
-- name    : GlobalTheory.T.exists_torsion_point_from_fractionAlgClosure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:12:58.582411+00:00
-- url     : https://prove2.me/theorems/9b5e2ab8-0e60-5e8a-8269-bb31f3b1c347
-- title:
--   T: exists torsion point from fraction Alg Closure
-- statement:
--   The T construction uses the exists torsion point from fraction Alg Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionPointFromFractionAlgClosureStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionPointFromFractionAlgClosureStatement.lean#L10-L11

import Mathlib
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPointFromFractionAlgClosure
import Definitions.hex_d6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExtensionSecPull
import Definitions.hex_6e.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPointFromFractionAlgClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.UpExt GlobalTheory.FieldBaseChange ReciprocityTheory.ChartRestriction.G.DVR
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_torsion_point_from_fractionAlgClosure : ∀ (R : Type) [CommRing R] [IsDomain R] (A : PolAV (Sp (FractionRing R))) (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (em : Kb R →ₐ[FractionRing R] F) (N : ℕ), 1 ≤ N → ∀ x : TFK (R := R) F ⟶ A.A, x ^ N = 1 → ∃ y : TFK (R := R) (Kb R) ⟶ A.A, y ^ N = 1 ∧ x.left = spMap em.toRingHom ≫ y.left := by sorry
