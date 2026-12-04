-- Prove2me | Theorems.hex_4d.hex_bc.Thm_GlobalTheory_BCT_Peel_trOn_cross
-- name    : GlobalTheory.BCT.Peel.trOn_cross
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:42:23.566402+00:00
-- url     : https://prove2.me/theorems/4dbcfd9e-ad23-5010-b305-215e7b65cc71
-- title:
--   Peel: tr On cross
-- statement:
--   The Peel construction uses the tr On cross property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrOnOfNotFinite.lean#L170-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrOnOfNotFinite.lean#L170-L199

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_ad.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexProd
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_95.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrOnMapOfInjective
import Definitions.hex_15.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrOnOfNotFinite
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.Peel
variable {H X W : Type} [Group H] [AddCommGroup X] [Module ℂ X] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.BCT.Peel.trOn_cross {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ H W) [σ.IsIrreducible]
    (τ : Representation ℂ H X) (ρ : Representation ℂ H V) (j : τ.IntertwiningMap ρ)
    (hj : Function.Injective j.toLinearMap) (h : ∀ x, j.toLinearMap x ∈ LocUniq.isoPart σ ρ) (K : Subgroup H)
    (B : τ.IntertwiningMap τ) (A A' : X →ₗ[ℂ] X) (a a' : W →ₗ[ℂ] W) (ha : ∀ v ∈ fixed σ K, a v ∈ fixed σ K)
    (ha' : ∀ v ∈ fixed σ K, a' v ∈ fixed σ K)
    (hA : ∀ (s : σ.IntertwiningMap τ) w, A (s.toLinearMap w) = s.toLinearMap (a w))
    (hA' : ∀ (s : σ.IntertwiningMap τ) w, A' (s.toLinearMap w) = s.toLinearMap (a' w)) :
    trOn (fixed τ K) (A ∘ₗ B.toLinearMap) * trOn (fixed σ K) a' =
      trOn (fixed σ K) a * trOn (fixed τ K) (A' ∘ₗ B.toLinearMap) := by sorry
