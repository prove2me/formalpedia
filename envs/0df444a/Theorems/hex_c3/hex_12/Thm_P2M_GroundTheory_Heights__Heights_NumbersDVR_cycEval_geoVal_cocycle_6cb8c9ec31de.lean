-- Prove2me | Theorems.hex_c3.hex_12.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_geoVal_cocycle_6cb8c9ec31de
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_geoVal_cocycle_6cb8c9ec31de
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T04:10:11.027518+00:00
-- url     : https://prove2.me/theorems/c312610d-5fac-4fff-b1ba-8578be3fd489
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval geo Val cocycle 6cb8c9ec31de: P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval geo Val cocycle 6cb8c9ec31de
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval geo Val cocycle 6cb8c9ec31de construction uses the P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval geo Val cocycle 6cb8c9ec31de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairCocycle.lean#L253-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairCocycle.lean#L253-L281

import Mathlib
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_6f.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsMultiHomogIdealSpanSingleton
import Definitions.hex_2f.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsCN
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_fa.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialQuotDim
import Definitions.hex_c3.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealCorresp
import Definitions.hex_3e.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealMultiHomog
import Definitions.hex_dc.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDimStrictDrop
import Definitions.hex_fa.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVerticalDivisorsCommute
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {K : Type*} {ι : K → Type*} {R : Type*} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_geoVal_cocycle_6cb8c9ec31de {A : Ideal (MRing ι R) → List (K → ℤ) → ℤ}
    {Z Z' : Ideal (MRing ι R) → ℤ} (hZ : (Function.support Z).Finite)
    (hZ' : (Function.support Z').Finite) (hp : ∀ W, PermInv (A W))
    (ha : ∀ W, Z W ≠ 0 → HeadAdd (A W)) (ha' : ∀ W, Z' W ≠ 0 → HeadAdd (A W)) (k : ℕ)
    (a b c : K → ℤ)
    (hC : ∀ l, cycEval (fun W => A W ((b - c) :: l)) Z = cycEval (fun W => A W ((a - b) :: l)) Z') :
    cycEval (fun W => geoVal (A W) k a c) (Z + Z') =
      cycEval (fun W => geoVal (A W) k a b) Z + cycEval (fun W => geoVal (A W) k b c) Z' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«cycEval_geoVal_cocycle» := P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_geoVal_cocycle_6cb8c9ec31de
