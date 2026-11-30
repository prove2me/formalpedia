-- Prove2me | Theorems.hex_58.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_HT_TowerPoint_lam_tau_act
-- name    : GlobalTheory.CompanionTheory.Ar.HT.TowerPoint.lam_tau_act
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:54:27.749438+00:00
-- url     : https://prove2.me/theorems/586fc1d4-fa55-5260-b018-f8b31bf942eb
-- title:
--   Tower Point: lam tau act
-- statement:
--   The Tower Point construction uses the lam tau act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PolarisedDivisibleGroupExists.lean#L344-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PolarisedDivisibleGroupExists.lean#L344-L356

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
variable {La L : Type} [AddCommGroup La] [AddCommGroup L] [Module O L] {X : OrdTower p O La L}
  {G : PDivGroup p O} {e : ∀ n, G.A n ≃ₐ[O] X.A n} {τ : La →+ G.Tate}

theorem GlobalTheory.CompanionTheory.Ar.HT.TowerPoint.lam_tau_act {B : La →ₗ[ℤ] La →ₗ[ℤ] ℤ} {ζ : ℕ → Oˣ} {lam : G ⟶ G.dual}
    (hlam : ∀ (a b : La) n, (e n (charElem (tateMap G G.dual O lam (τ a)) n)).1 (lev p n b) =
      ((ζ n ^ B a b : Oˣ) : O))
    {φ ψ : La → La} {f : G ⟶ G}
    (hf : ∀ n (g : G.A n) (a : La), (e n (f.app n g)).1 (lev p n a) = (e n g).1 (lev p n (φ a)))
    (hadj : ∀ x y, B (ψ x) y = B x (φ y)) (x : La) :
    tateMap G G.dual O lam (τ (ψ x)) =
      tateMap _ _ O (dualHom G G f) (tateMap G G.dual O lam (τ x)) := by sorry
