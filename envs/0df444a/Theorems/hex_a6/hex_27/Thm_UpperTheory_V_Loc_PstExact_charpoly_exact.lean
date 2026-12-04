-- Prove2me | Theorems.hex_a6.hex_27.Thm_UpperTheory_V_Loc_PstExact_charpoly_exact
-- name    : UpperTheory.V.Loc.PstExact.charpoly_exact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:12:29.729625+00:00
-- url     : https://prove2.me/theorems/a6272d8e-cbe9-5dc5-9194-661e625d7ae5
-- title:
--   Pst Exact: charpoly exact
-- statement:
--   The Pst Exact construction uses the charpoly exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PstExact.lean#L13-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PstExact.lean#L13-L38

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

theorem UpperTheory.V.Loc.PstExact.charpoly_exact {K M₀ M₁ M₂ : Type} [Field K] [AddCommGroup M₀] [Module K M₀] [FiniteDimensional K M₀]
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁] [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    (i : M₀ →ₗ[K] M₁) (p : M₁ →ₗ[K] M₂) (hk : LinearMap.ker p ≤ LinearMap.range i) (hp : Function.Surjective p)
    (hd : finrank K M₁ = finrank K M₀ + finrank K M₂) (hpi : ∀ x, p (i x) = 0)
    (T₀ : End K M₀) (T₁ : End K M₁) (T₂ : End K M₂) (h₀ : ∀ x, i (T₀ x) = T₁ (i x)) (h₂ : ∀ x, p (T₁ x) = T₂ (p x)) :
    T₁.charpoly = T₀.charpoly * T₂.charpoly := by sorry
