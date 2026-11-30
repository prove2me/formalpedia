-- Prove2me | Theorems.hex_84.hex_03.Thm_GlobalTheory_AnArc_eq_mul_thetaCharOff
-- name    : GlobalTheory.AnArc.eq_mul_thetaCharOff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:22:29.397583+00:00
-- url     : https://prove2.me/theorems/8403edaf-fa31-4931-8f57-3169b7e9217d
-- title:
--   An Arc: eq mul theta Char Off
-- statement:
--   The An Arc construction uses the eq mul theta Char Off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CharEqOfThetaCharEqMul.lean#L359-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CharEqOfThetaCharEqMul.lean#L359-L401

import Mathlib
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SmulPeriodMapMkZeroFstEqNegForm
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
import Definitions.hex_0e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TwoDvdMultiplierOfThetaZActEqUnitMul
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi thetaChar thetaCharOff omegaStd)
open ReciprocityTheory.PTheta Matrix
open GlobalTheory.AnArc
open ThetaCompare
variable {O : Type} [CommRing O] [StarRing O] {A : AnArc O}
variable {g : ℕ} {Φ : A.V ≃ₗ[ℂ] (Fin g → ℂ)} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] A.La} {S : Finset (Fin g)}
  {τ : ℂ → Matrix (Fin g) (Fin g) ℂ}

theorem GlobalTheory.AnArc.eq_mul_thetaCharOff (hEF : ∀ u v, A.EF (bas u) (bas v) = -omegaStd u v)
    (hS : ∀ u, (bas u).y = 0 ↔ ∀ k ∈ S, u (.inr k) = 0)
    (hΦ : ∀ w u, Φ (A.Pw w (bas u)) = τ w *ᵥ ofIntVec (fun k => u (.inr k)) + ofIntVec (fun k => u (.inl k)))
    {th : (Fin A.gB → ℂ) → ℂ} {w : ℂ} {v : A.V}
    (hsum : Summable fun μ => A.term 1 0 th μ v * eTwoPi (w * A.exponent 1 0 μ))
    (hτ : τ w ∈ SiegelH (Fin g)) {a b : Fin g → ℝ} (ha : ∀ k ∈ S, a k = 0) {c : ℂ}
    (h : ∀ l, A.Sum 1 0 th w (v + (l, 0)) =
      c * thetaChar (τ w) (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) (Φ (v + (l, 0)))) :
    th v.2 = c * thetaCharOff S (τ w) (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) (Φ v) := by sorry
