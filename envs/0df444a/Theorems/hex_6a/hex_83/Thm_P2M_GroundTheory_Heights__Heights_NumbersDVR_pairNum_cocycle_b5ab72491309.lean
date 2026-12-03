-- Prove2me | Theorems.hex_6a.hex_83.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_cocycle_b5ab72491309
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_cocycle_b5ab72491309
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T04:12:00.568545+00:00
-- url     : https://prove2.me/theorems/6a830b1b-26dc-42df-a964-3e029d4e7cb2
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR pair Num cocycle b5ab72491309: P2 M Ground Theory Heights  Heights Numbers DVR pair Num cocycle b5ab72491309
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR pair Num cocycle b5ab72491309 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR pair Num cocycle b5ab72491309 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairCocycle.lean#L570-L612
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairCocycle.lean#L570-L612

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_cocycle_b5ab72491309 (hFI : FlagIndependence.Statement)
    (hC2 : VerticalDivisorsCommute.Statement.{0}) (h3 : IntNumAddFirst.Statement.{0})
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ)
    {Ω : Type} [Field Ω] [Algebra O Ω] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {y : (Σ k, ι k) → Ω} {d : ℕ} (hP : IsModelOver (pointIdeal O y) d)
    {N : ℕ} {E : Type} [AddCommGroup E] [Module Ω E] {B B' B'' : ChartBundle O (segreVec y) N E}
    (hS : SameGenericFibre ϖ B B') (hS' : SameGenericFibre ϖ B' B'')
    {w w' w'' : Module.Basis (Fin N) Ω E} {x x' x'' : Fin N → K → ℤ}
    {f g f' g' f'' g'' : Fin N → MRing ι O}
    (hp₁ : IsFlagPair ϖ y B B' w w' x x' f g) (hp₂ : IsFlagPair ϖ y B' B'' w' w'' x' x'' f' g')
    (hp₃ : IsFlagPair ϖ y B B'' w w'' x x'' f'' g'')
    {k : ℕ} {Gs Gs' Gs'' : Fin N → MvPolynomial (Fin N ⊕ Fin N) ℤ}
    (hG : IsPairExpansion k (psum (Fin N) ℤ k) Gs) (hG' : IsPairExpansion k (psum (Fin N) ℤ k) Gs')
    (hG'' : IsPairExpansion k (psum (Fin N) ℤ k) Gs'')
    {Q : List (K → ℤ)} (hQ : Q.length + k = d + 1) :
    pairNum (pointIdeal O y) x x'' f'' g'' Gs'' Q =
      pairNum (pointIdeal O y) x x' f g Gs Q + pairNum (pointIdeal O y) x' x'' f' g' Gs' Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«pairNum_cocycle» := P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_cocycle_b5ab72491309
