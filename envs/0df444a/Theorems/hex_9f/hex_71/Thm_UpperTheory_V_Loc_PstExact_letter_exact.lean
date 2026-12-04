-- Prove2me | Theorems.hex_9f.hex_71.Thm_UpperTheory_V_Loc_PstExact_letter_exact
-- name    : UpperTheory.V.Loc.PstExact.letter_exact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:12:42.364183+00:00
-- url     : https://prove2.me/theorems/9f71c42d-b5ba-5e14-a395-87761f1e83e9
-- title:
--   Pst Exact: letter exact
-- statement:
--   The Pst Exact construction uses the letter exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PstExact.lean#L40-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PstExact.lean#L40-L64

import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatches
import Definitions.hex_c8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimension
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariant
import Definitions.hex_30.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PstExact
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
  GlobalTheory.WeilDeligne TensorProduct Module GlobalTheory.Pst.DpstMap GlobalTheory.Pst.DmapNonzero
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.PstExact

theorem UpperTheory.V.Loc.PstExact.letter_exact {LL U D₀ D₁ D₂ : Type} [Field LL] [Field U] [AddCommGroup D₀] [Module LL D₀] [AddCommGroup D₁]
    [Module LL D₁] [AddCommGroup D₂] [Module LL D₂] (m₀ : U →+* End LL D₀) (m₁ : U →+* End LL D₁)
    (m₂ : U →+* End LL D₂) (F : Type) [Field F] [Algebra LL F] (τ : U →+* F) (S : D₀ →ₗ[LL] D₁) (T : D₁ →ₗ[LL] D₂)
    (hS : ∀ c, S ∘ₗ m₀ c = m₁ c ∘ₗ S) (hT : ∀ c, T ∘ₗ m₁ c = m₂ c ∘ₗ T) (he : Function.Exact S T)
    (hs : Function.Surjective T) :
    LinearMap.ker (letterLin m₁ m₂ F τ T hT) ≤ LinearMap.range (letterLin m₀ m₁ F τ S hS) := by sorry
