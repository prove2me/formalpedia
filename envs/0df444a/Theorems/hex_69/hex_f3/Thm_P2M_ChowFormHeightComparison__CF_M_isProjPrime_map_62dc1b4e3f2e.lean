-- Prove2me | Theorems.hex_69.hex_f3.Thm_P2M_ChowFormHeightComparison__CF_M_isProjPrime_map_62dc1b4e3f2e
-- name    : P2M_ChowFormHeightComparison__CF_M_isProjPrime_map_62dc1b4e3f2e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:51:48.941108+00:00
-- url     : https://prove2.me/theorems/69f38586-6d85-549a-aa69-beb05ef6b7dd
-- title:
--   P2 M Chow Form Height Comparison  CF M is Proj Prime map 62dc1b4e3f2e: P2 M Chow Form Height Comparison  CF M is Proj Prime map 62dc1b4e3f2e
-- statement:
--   The P2 M Chow Form Height Comparison  CF M is Proj Prime map 62dc1b4e3f2e construction uses the P2 M Chow Form Height Comparison  CF M is Proj Prime map 62dc1b4e3f2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsProjPrimeOfRelComps.lean#L48-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsProjPrimeOfRelComps.lean#L48-L70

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

theorem P2M_ChowFormHeightComparison__CF_M_isProjPrime_map_62dc1b4e3f2e {W : Ideal (MvPolynomial (Fin m) (𝓞 K))} (hW : IsProjPrime W) (h : W.comap CC = ⊥) :
    IsProjPrime (W.map φ) := by sorry

alias «ChowFormHeightComparison₂».«CF».«M».«isProjPrime_map» := P2M_ChowFormHeightComparison__CF_M_isProjPrime_map_62dc1b4e3f2e
