-- Prove2me | Theorems.hex_c5.hex_d4.Thm_P2M_ChowFormHeightComparison__CF_M_isPrime_map_b0460a2b0cb2
-- name    : P2M_ChowFormHeightComparison__CF_M_isPrime_map_b0460a2b0cb2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:05:39.020917+00:00
-- url     : https://prove2.me/theorems/c5d4845b-e346-4965-923f-6809cef7215f
-- title:
--   P2 M Chow Form Height Comparison  CF M is Prime map b0460a2b0cb2: P2 M Chow Form Height Comparison  CF M is Prime map b0460a2b0cb2
-- statement:
--   The P2 M Chow Form Height Comparison  CF M is Prime map b0460a2b0cb2 construction uses the P2 M Chow Form Height Comparison  CF M is Prime map b0460a2b0cb2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsProjPrimeOfRelComps.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsProjPrimeOfRelComps.lean#L31-L34

import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_11.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LowerBoundConditional
import Definitions.hex_e5.hex_26.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IsProjPrimeOfRelComps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField IsDedekindDomain
open GroundTheory.Heights₂.Heights
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.M
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
local notation "φ" => (MvPolynomial.map (algebraMap (𝓞 K) K) : MvPolynomial (Fin m) (𝓞 K) →+* MvPolynomial (Fin m) K)
local notation "CC" => (C : 𝓞 K →+* MvPolynomial (Fin m) (𝓞 K))

theorem P2M_ChowFormHeightComparison__CF_M_isPrime_map_b0460a2b0cb2 {W : Ideal (MvPolynomial (Fin m) (𝓞 K))} (hW : W.IsPrime) (h : W.comap CC = ⊥) :
    (W.map φ).IsPrime := by sorry

alias «ChowFormHeightComparison₂».«CF».«M».«isPrime_map» := P2M_ChowFormHeightComparison__CF_M_isPrime_map_b0460a2b0cb2
