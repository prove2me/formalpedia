-- Prove2me | Theorems.hex_64.hex_ed.Thm_GlobalTheory_PstLine_stable_of_models
-- name    : GlobalTheory.PstLine.stable_of_models
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:33:18.038092+00:00
-- url     : https://prove2.me/theorems/64ed71ad-c0fa-5d8b-87a6-0cdcd8232e76
-- title:
--   Pst Line: stable of models
-- statement:
--   The Pst Line construction uses the stable of models property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalGaloisRepDecompositionInduced.lean#L474-L495
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalGaloisRepDecompositionInduced.lean#L474-L495

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_35.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepDecompositionInduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.PstLine
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] {Bw : LocBridge l E Ω Gw O} {a : ℕ}

theorem GlobalTheory.PstLine.stable_of_models {r : ↥Gw →* GL (Fin a) (Om l)} {c : ↥Gw →* GL (Fin 1) (Om l)}
    {L₁ L₂ L : FinExt l} (hL₁ : L₁.1 ≤ L.1) (hL₂ : L₂.1 ≤ L.1) {r₂ : ↥Gw →* GL (Fin a) ↥L₂.1}
    {c₁ : ↥Gw →* GL (Fin 1) ↥L₁.1} (hm₂ : IsModel Bw r L₂ r₂) (hm₁ : IsModel Bw c L₁ c₁)
    {v : Fin a → Om l} (hvL : ∀ j, v j ∈ L.1)
    (hvec : ∀ g, (r g : Matrix (Fin a) (Fin a) (Om l)).mulVec v = (c g : Matrix (Fin 1) (Fin 1) (Om l)) 0 0 • v)
    (g : ↥Gw) : ((upRep hL₂ a r₂) g : Matrix (Fin a) (Fin a) ↥L.1).mulVec (fun j => ⟨v j, hvL j⟩) =
      IntermediateField.inclusion hL₁ ((c₁ g : Matrix (Fin 1) (Fin 1) ↥L₁.1) 0 0) •
        (fun j => ⟨v j, hvL j⟩ : Fin a → ↥L.1) := by sorry
