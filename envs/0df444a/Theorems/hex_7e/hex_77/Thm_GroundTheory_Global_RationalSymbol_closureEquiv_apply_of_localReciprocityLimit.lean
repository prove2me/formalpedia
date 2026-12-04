-- Prove2me | Theorems.hex_7e.hex_77.Thm_GroundTheory_Global_RationalSymbol_closureEquiv_apply_of_localReciprocityLimit
-- name    : GroundTheory.Global.RationalSymbol.closureEquiv_apply_of_localReciprocityLimit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:28:30.40799+00:00
-- url     : https://prove2.me/theorems/7e77a908-6b54-519a-b218-96eb459d3887
-- title:
--   Rational Symbol: closure Equiv apply of local Reciprocity Limit
-- statement:
--   The Rational Symbol construction uses the closure Equiv apply of local Reciprocity Limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalLocal.lean#L47-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalLocal.lean#L47-L68

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
noncomputable section
open GroundTheory.Global.RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ))

theorem GroundTheory.Global.RationalSymbol.closureEquiv_apply_of_localReciprocityLimit (x : (v.adicCompletion ℚ)ˣ)
    {τ : AlgebraicClosure (v.adicCompletion ℚ) ≃ₐ[v.adicCompletion ℚ]
      AlgebraicClosure (v.adicCompletion ℚ)}
    (hτ : (τ : TopologicalAbelianization (AlgebraicClosure (v.adicCompletion ℚ) ≃ₐ[v.adicCompletion ℚ]
      AlgebraicClosure (v.adicCompletion ℚ))) =
        LocalField.localReciprocityLimit (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ)) x)
    {τ' : AlgebraicClosure ℚ_[prime v] ≃ₐ[ℚ_[prime v]] AlgebraicClosure ℚ_[prime v]}
    (hτ' : (τ' : TopologicalAbelianization (AlgebraicClosure ℚ_[prime v] ≃ₐ[ℚ_[prime v]]
      AlgebraicClosure ℚ_[prime v])) =
        LocalField.localReciprocityLimit ℚ_[prime v] (AlgebraicClosure ℚ_[prime v])
          (Units.map (padicRingEquiv v).toRingHom.toMonoidHom x))
    {y : AlgebraicClosure (v.adicCompletion ℚ)}
    (hy : y ∈ LocalField.maximalAbelianExtension (v.adicCompletion ℚ)
      (AlgebraicClosure (v.adicCompletion ℚ))) :
    closureEquiv v (τ y) = τ' (closureEquiv v y) := by sorry
