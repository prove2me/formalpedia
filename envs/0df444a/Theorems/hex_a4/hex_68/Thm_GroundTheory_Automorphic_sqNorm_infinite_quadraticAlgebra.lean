-- Prove2me | Theorems.hex_a4.hex_68.Thm_GroundTheory_Automorphic_sqNorm_infinite_quadraticAlgebra
-- name    : GroundTheory.Automorphic.sqNorm_infinite_quadraticAlgebra
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:51:59.122059+00:00
-- url     : https://prove2.me/theorems/a468f1e5-6ee7-5f47-af19-32d74378c265
-- title:
--   Automorphic: sq Norm infinite quadratic Algebra
-- statement:
--   The Automorphic construction uses the sq Norm infinite quadratic Algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianBinaryValues.lean#L115-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianBinaryValues.lean#L115-L159

import Mathlib
import Definitions.hex_25.hex_45.Def_GroundTheory_AutomorphicForms_HermitianLocalSplit
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_16.hex_90.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteMap
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open NumberField IsDedekindDomain GroundTheory.Global Filter
open NumberField.InfinitePlace.Completion
universe u
variable {K : Type u} [Field K] [NumberField K]
open scoped NumberField.LiesOver
open GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
variable {γ t : K} [Fact (∀ r : K, r ^ 2 ≠ -γ + t * r)]

theorem GroundTheory.Automorphic.sqNorm_infinite_quadraticAlgebra {d β : K} (hd0 : d ≠ 0) (hβ : β ≠ 0)
    (w : InfinitePlace (QuadraticAlgebra K (-γ) t))
    (hgood : SqNorm (algebraMap K (w.comap (algebraMap K (QuadraticAlgebra K (-γ) t))).Completion d)
        (algebraMap K _ β) ∨
      ∀ r : (w.comap (algebraMap K (QuadraticAlgebra K (-γ) t))).Completion,
        r ^ 2 ≠ algebraMap K _ (t ^ 2 - 4 * γ)) :
    SqNorm (algebraMap (QuadraticAlgebra K (-γ) t) w.Completion
        (algebraMap K (QuadraticAlgebra K (-γ) t) d))
      (algebraMap (QuadraticAlgebra K (-γ) t) w.Completion
        (algebraMap K (QuadraticAlgebra K (-γ) t) β)) := by sorry
