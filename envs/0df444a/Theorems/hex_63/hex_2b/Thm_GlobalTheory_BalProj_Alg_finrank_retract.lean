-- Prove2me | Theorems.hex_63.hex_2b.Thm_GlobalTheory_BalProj_Alg_finrank_retract
-- name    : GlobalTheory.BalProj.Alg.finrank_retract
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:31:06.317382+00:00
-- url     : https://prove2.me/theorems/632bd5b1-606c-52f1-af3a-205611151491
-- title:
--   Alg: finrank retract
-- statement:
--   The Alg construction uses the finrank retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BalancedSymmetricLieTensorsFiniteProjectiveRank.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BalancedSymmetricLieTensorsFiniteProjectiveRank.lean#L51-L58

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigRank
import Definitions.hex_03.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BalancedSymmetricLieTensorsFiniteProjectiveRank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.BalProj GlobalTheory.BalProj.Alg
open Module

theorem GlobalTheory.BalProj.Alg.finrank_retract {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] (N : Submodule R M) (r : M →ₗ[R] N) (hr : r ∘ₗ N.subtype = LinearMap.id)
    (k : Type) [Field k] [Algebra R k] :
    (finrank k (k ⊗[R] N) : k) = algebraMap R k (LinearMap.trace R M (N.subtype ∘ₗ r)) := by sorry
