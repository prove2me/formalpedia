-- Prove2me | Theorems.hex_b7.hex_d8.Thm_GlobalTheory_T_tensor_relation_lattice_nonzerodivisor
-- name    : GlobalTheory.T.tensor_relation_lattice_nonzerodivisor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:03:20.634486+00:00
-- url     : https://prove2.me/theorems/b7d8de44-37b2-579e-abbe-40131b00cc5e
-- title:
--   T: tensor relation lattice nonzerodivisor
-- statement:
--   The T construction uses the tensor relation lattice nonzerodivisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorRelationLatticeNonzerodivisorStatement.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorRelationLatticeNonzerodivisorStatement.lean#L18-L19

import Mathlib
import Definitions.hex_cc.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRelationLatticeNonzerodivisor
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_05.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRelationLatticeNonzerodivisorStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tensor_relation_lattice_nonzerodivisor : ∀ (A R : Type) [CommRing A] [CommRing R] [Algebra A R] (h : ℕ) (P Q : Type) [AddCommGroup P] [Module A P] [Module.Projective A P] [AddCommGroup Q] [Module A Q] (κ : P →ₗ[A] (Fin h → A)) (t : P →ₗ[A] Q) (π : A), Function.Injective κ → baseOf π h ≤ LinearMap.range κ → algebraMap A R π ∈ nonZeroDivisors R → Function.Surjective t → ∀ (r : ℕ) (x : Fin r → P) (c : Fin r → R), ∑ l, c l ⊗ₜ[A] t (x l) = 0 ↔ ∑ l, c l • piMap (algebraMap A R) (Fin h) (κ (x l)) ∈ Submodule.span R {z | ∃ x₀ : P, t x₀ = 0 ∧ z = piMap (algebraMap A R) (Fin h) (κ x₀)} := by sorry
