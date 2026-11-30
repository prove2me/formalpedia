-- Prove2me | Theorems.hex_bc.hex_fd.Thm_GlobalTheory_SelmerLevel_divComp_equiv
-- name    : GlobalTheory.SelmerLevel.divComp_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:44:52.806619+00:00
-- url     : https://prove2.me/theorems/bcfda42a-00bd-50a4-b004-1ca56d92b5c3
-- title:
--   Selmer Level: div Comp equiv
-- statement:
--   The Selmer Level construction uses the div Comp equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompatibleCoboundaries.lean#L274-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompatibleCoboundaries.lean#L274-L287

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompatibleCoboundaries
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerLevel
variable {O O' : Type} [CommRing O] [IsDomain O] [CommRing O'] [IsDomain O'] [Algebra O O']
  [FaithfulSMul O O'] [Module.Finite O O'] {ι : Type} [Fintype ι] (b : Module.Basis ι O O')
attribute [local instance] FractionRing.liftAlgebra
open Formalism.MainNotions.BlochKatoReduction

theorem GlobalTheory.SelmerLevel.divComp_equiv {Γ O₀ : Type} [Group Γ] [CommRing O₀] (φ : O₀ →+* O) {r : ℕ}
    (ρ : Γ →* GL (Fin r) O₀) (χ : Γ →* O₀ˣ) (a : ι) (g : Γ) (m : Fin r → KmodO O') :
    (divComp b r).p a (twRep ((algebraMap O O').comp φ) ρ χ 1 g m) =
      twRep φ ρ χ 1 g ((divComp b r).p a m) := by sorry
