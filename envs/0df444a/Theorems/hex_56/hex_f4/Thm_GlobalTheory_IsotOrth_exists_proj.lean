-- Prove2me | Theorems.hex_56.hex_f4.Thm_GlobalTheory_IsotOrth_exists_proj
-- name    : GlobalTheory.IsotOrth.exists_proj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:39:42.328094+00:00
-- url     : https://prove2.me/theorems/56f4dade-c4e6-533c-9903-b02edf476c83
-- title:
--   Isot Orth: exists proj
-- statement:
--   The Isot Orth construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFiniteClass.lean#L209-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFiniteClass.lean#L209-L258

import Mathlib
import Definitions.hex_97.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjSubConjSub
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2 Formalism.L2.NG Formalism.AUTREP Formalism.IndefR.principalLevelFrame
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IsotOrth
variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem GlobalTheory.IsotOrth.exists_proj (ρ : G →* Module.End ℂ V) (hunit : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)
    (K : Subgroup G) (U Wf : Submodule ℂ V) [FiniteDimensional ℂ Wf]
    (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (hWU : Wf ≤ U) (hWfix : ∀ w ∈ Wf, ∀ k ∈ K, ρ k w = w)
    (hmemW : ∀ w ∈ U, (∀ k ∈ K, ρ k w = w) → w ∈ Wf)
    (horb : ∀ y ∈ U, ((fun k : G => ρ k y) '' (K : Set G)).Finite) (x : V) (hx : ∀ k ∈ K, ρ k x = x) :
    ∃ u ∈ U, ∀ y ∈ U, inner ℂ (x - u) y = 0 := by sorry
