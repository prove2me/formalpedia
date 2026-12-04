-- Prove2me | Theorems.hex_52.hex_d5.Thm_GlobalTheory_DefFree_exists_adForms_value
-- name    : GlobalTheory.DefFree.exists_adForms_value
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:17:06.706032+00:00
-- url     : https://prove2.me/theorems/52d53b05-e179-53be-8b24-13485f1de3ef
-- title:
--   Def Free: exists ad Forms value
-- statement:
--   The Def Free construction uses the exists ad Forms value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsMultiplicityMapPrescribedValueDefinite.lean#L17-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsMultiplicityMapPrescribedValueDefinite.lean#L17-L60

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_a5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultiplicityMapPrescribedValueDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefFree

theorem GlobalTheory.DefFree.exists_adForms_value {G Γ W : Type} [Group G] [Group Γ] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (ι : Γ →* G) (ρ : Γ →* Module.End ℂ W) (J : Subgroup G) (χ : J →* ℂˣ) (hχ : ∀ k, χ k = 1) (x₀ : G)
    (hfree : ∀ γ : Γ, ∀ k ∈ J, ι γ * x₀ = x₀ * k → γ = 1) (w : W) :
    ∃ f ∈ Formalism.IndefR.Bridge.AdForms ι ρ J χ, f x₀ = w ∧
      ∀ y, (¬ ∃ γ : Γ, ∃ k ∈ J, y = ι γ * x₀ * k) → f y = 0 := by sorry
