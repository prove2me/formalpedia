-- Prove2me | Theorems.hex_9a.hex_97.Thm_GlobalTheory_CM_lie_tensor_line
-- name    : GlobalTheory.CM.lie_tensor_line
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:36:20.176433+00:00
-- url     : https://prove2.me/theorems/9a974b4e-e234-5ab7-b68f-97858888e6c5
-- title:
--   CM: lie tensor line
-- statement:
--   The CM construction uses the lie tensor line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LieTensorLine.lean#L22-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LieTensorLine.lean#L22-L44

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_1c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieTensorLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CM

theorem GlobalTheory.CM.lie_tensor_line :
    ∀ (R O : Type) [CommRing R] [CommRing O] [Algebra O R] (G A : Over (Sp R)) [GrpObj G]
      [IsCommMonObj G] [GrpObj A] [IsCommMonObj A] (a : OAct O G) (b : OAct O A) (M : Type)
      [AddCommGroup M] [Module O M] (t : Serre.IsTensor A b G a M) (v : epsR R ⟶ G),
      Module.Finite O M → Module.Projective O M → IsLieBasis ![v] →
      (∀ c, IsLieComb ![algebraMap O R c] ![v] (v ≫ a.act c)) →
      ∃ e : TensorProduct O R M → (epsR R ⟶ A), Function.Injective e ∧
        (∀ u, IsTangent u ↔ u ∈ Set.range e) ∧ (∀ z z', e (z + z') = e z * e z') ∧
        (∀ (r : R) z, IsLieComb ![r] ![e z] (e (r • z))) ∧
        ∀ m, e (TensorProduct.tmul O 1 m) = v ≫ t.tmul m := by sorry
