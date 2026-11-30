-- Prove2me | Theorems.hex_5a.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_HT_TowerPoint_tateMap_bijective
-- name    : GlobalTheory.CompanionTheory.Ar.HT.TowerPoint.tateMap_bijective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:08:13.798359+00:00
-- url     : https://prove2.me/theorems/5a3e04b9-61d8-5395-8bfa-c65c8a070b75
-- title:
--   Tower Point: tate Map bijective
-- statement:
--   The Tower Point construction uses the tate Map bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PolarisedDivisibleGroupExists.lean#L374-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PolarisedDivisibleGroupExists.lean#L374-L394

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_9c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompleteIntegersPropertiesStatement
import Definitions.hex_76.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedLatticeTowerExistsStatement
import Definitions.hex_00.hex_87.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupFromTowerStatement
import Definitions.hex_34.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerCompatibilityStatement
import Definitions.hex_ea.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerDualStatement
import Definitions.hex_31.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerFreeStatement
import Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_67.hex_f7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisRest
import Definitions.hex_30.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedDivisibleGroupExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.TowerPoint
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]

theorem GlobalTheory.CompanionTheory.Ar.HT.TowerPoint.tateMap_bijective {G : PDivGroup p O} (lam : G ⟶ G.dual) (ε : (mu p O).Tate)
    (hε : Function.Bijective fun a : ℤ_[p] => (a • ε : (mu p O).Tate))
    (hp2 : Function.Bijective (pairing G O).flip)
    (Bp : G.Tate →ₗ[ℤ_[p]] G.Tate →ₗ[ℤ_[p]] ℤ_[p]) (hB : Function.Bijective Bp)
    (h : ∀ x y, pairing G O y (tateMap G G.dual O lam x) = Bp x y • ε) :
    Function.Bijective (tateMap G G.dual O lam) := by sorry
