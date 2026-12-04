-- Prove2me | Theorems.hex_9c.hex_e1.Thm_GlobalTheory_Per_DirectSumHT_equivariant
-- name    : GlobalTheory.Per.DirectSumHT.equivariant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:12:49.427667+00:00
-- url     : https://prove2.me/theorems/9ce1e195-ef39-59ec-adf7-f02d4ea74d4c
-- title:
--   Direct Sum HT: equivariant
-- statement:
--   The Direct Sum HT construction uses the equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DirectSumDeRhamCrystallineJumpsAdd.lean#L163-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DirectSumDeRhamCrystallineJumpsAdd.lean#L163-L178

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_b4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndepOnOfInvariant
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemMaxUnramifiedOfCrystallineRatio
import Definitions.hex_dc.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioInvariantInK0
import Definitions.hex_b7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLe
import Definitions.hex_f0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DirectSumDeRhamCrystallineJumpsAdd
import Theorems.hex_15.hex_c4.Thm_GlobalTheory_MemLoc_CrisUnique_equivariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.DirectSumHT
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
    {ρ : Representation LL G V} {ρ' : Representation LL G V'}
variable {V₁ : Type} [AddCommGroup V₁] [Module LL V₁] [Module Qp V₁] [IsScalarTower Qp LL V₁]
    {V₂ : Type} [AddCommGroup V₂] [Module LL V₂] [Module Qp V₂] [IsScalarTower Qp LL V₂]
    {ρ₁ : Representation LL G V₁} {ρ₂ : Representation LL G V₂}
omit [Module Qp V] [IsScalarTower Qp LL V] [Module Qp V₁] [IsScalarTower Qp LL V₁]
  [Module Qp V₂] [IsScalarTower Qp LL V₂]

theorem GlobalTheory.Per.DirectSumHT.equivariant (e : V ≃ₗ[LL] V₁ × V₂) (he : ∀ g v, e (ρ g v) = (ρ₁ g (e v).1, ρ₂ g (e v).2)) :
    (∀ g v, (e.symm.toLinearMap ∘ₗ LinearMap.inl LL V₁ V₂) (ρ₁ g v) =
      ρ g ((e.symm.toLinearMap ∘ₗ LinearMap.inl LL V₁ V₂) v)) ∧
    (∀ g v, (e.symm.toLinearMap ∘ₗ LinearMap.inr LL V₁ V₂) (ρ₂ g v) =
      ρ g ((e.symm.toLinearMap ∘ₗ LinearMap.inr LL V₁ V₂) v)) ∧
    (∀ g v, (LinearMap.fst LL V₁ V₂ ∘ₗ e.toLinearMap) (ρ g v) =
      ρ₁ g ((LinearMap.fst LL V₁ V₂ ∘ₗ e.toLinearMap) v)) ∧
    (∀ g v, (LinearMap.snd LL V₁ V₂ ∘ₗ e.toLinearMap) (ρ g v) =
      ρ₂ g ((LinearMap.snd LL V₁ V₂ ∘ₗ e.toLinearMap) v)) := by sorry
