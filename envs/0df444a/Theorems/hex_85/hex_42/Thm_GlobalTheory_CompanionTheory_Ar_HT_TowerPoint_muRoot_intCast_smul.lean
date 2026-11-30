-- Prove2me | Theorems.hex_85.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_HT_TowerPoint_muRoot_intCast_smul
-- name    : GlobalTheory.CompanionTheory.Ar.HT.TowerPoint.muRoot_intCast_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:54:10.322952+00:00
-- url     : https://prove2.me/theorems/8542bfd4-9e79-50a1-91ac-163d47bca28a
-- title:
--   Tower Point: mu Root int Cast smul
-- statement:
--   The Tower Point construction uses the mu Root int Cast smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PolarisedDivisibleGroupExists.lean#L323-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PolarisedDivisibleGroupExists.lean#L323-L339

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

theorem GlobalTheory.CompanionTheory.Ar.HT.TowerPoint.muRoot_intCast_smul (ζ : ℕ → Oˣ) (h0 : (fun n => ((ζ n : Oˣ) : O)) 0 = 1)
    (h : ∀ n, (fun n => ((ζ n : Oˣ) : O)) (n + 1) ^ p = (fun n => ((ζ n : Oˣ) : O)) n) (z : ℤ) (n : ℕ) :
    muRoot ((z : ℤ_[p]) • muTate O (fun n => ((ζ n : Oˣ) : O)) h0 h) n = ((ζ n ^ z : Oˣ) : O) := by sorry
