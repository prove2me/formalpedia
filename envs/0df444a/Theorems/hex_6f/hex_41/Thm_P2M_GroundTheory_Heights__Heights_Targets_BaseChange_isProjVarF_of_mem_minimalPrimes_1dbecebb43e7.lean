-- Prove2me | Theorems.hex_6f.hex_41.Thm_P2M_GroundTheory_Heights__Heights_Targets_BaseChange_isProjVarF_of_mem_minimalPrimes_1dbecebb43e7
-- name    : P2M_GroundTheory_Heights__Heights_Targets_BaseChange_isProjVarF_of_mem_minimalPrimes_1dbecebb43e7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:38:28.333171+00:00
-- url     : https://prove2.me/theorems/6f41de48-1c4a-5688-9b5a-9dfdbf01ba17
-- title:
--   P2 M Ground Theory Heights  Heights Targets Base Change is Proj Var F of mem minimal Primes 1dbecebb43e7: P2 M Ground Theory Heights  Heights Targets Base Change is Proj Var F of mem minimal Primes 1d
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Base Change is Proj Var F of mem minimal Primes 1dbecebb43e7 construction uses the P2 M Ground Theory Heights  Heights Targets Base Change is Proj Var F of mem minimal Primes 1dbecebb43e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/BaseChange.lean#L24-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/BaseChange.lean#L24-L42

import Mathlib
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_5a.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_BaseChangeMinimal
import Definitions.hex_3b.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsBaseChangeRelabel
import Definitions.hex_26.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PPFContracted
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_e4.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_BaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver)
noncomputable section
universe u u' v w
open GroundTheory.Heights₂.Heights.Targets.BaseChange
variable {F : Type*} [Field F] {F' : Type*} [Field F'] [Algebra F F'] {K : Type*} [Fintype K]
  {ι : K → Type*} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_BaseChange_isProjVarF_of_mem_minimalPrimes_1dbecebb43e7 {V : Ideal (MRingOver F ι)} {n : ℕ} (hV : IsProjVarF V n)
    {W : Ideal (MRingOver F' ι)}
    (hW : W ∈ (V.map (MvPolynomial.map (algebraMap F F'))).minimalPrimes) : IsProjVarF W n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«BaseChange».«isProjVarF_of_mem_minimalPrimes» := P2M_GroundTheory_Heights__Heights_Targets_BaseChange_isProjVarF_of_mem_minimalPrimes_1dbecebb43e7
