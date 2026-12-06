-- Prove2me | Theorems.hex_d6.hex_15.Thm_GlobalTheory_WeilIntegral_Local_exists_const_mul_unit
-- name    : GlobalTheory.WeilIntegral.Local.exists_const_mul_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:46:44.087293+00:00
-- url     : https://prove2.me/theorems/d615b2cd-83a3-5305-926a-1113c2c40d27
-- title:
--   Local: exists const mul unit
-- statement:
--   The Local construction uses the exists const mul unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingIntegral.lean#L75-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingIntegral.lean#L75-L120

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteDualNumber
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
import Definitions.hex_52.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingIntegral
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilIntegral GlobalTheory.WeilIntegral.Local
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v O Λ)
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
variable [IsAlgClosed C] [CharZero C]

theorem GlobalTheory.WeilIntegral.Local.exists_const_mul_unit (hΘ : HasCubeFn P.A) (hU : HasTrivialisingOpen P) (hT : TranslatesInto P)
    (hV : CubeValuesIntegral P) {B : Type} [CommRing B] [Algebra O B] [IsLocalRing B] [Module.Finite O B]
    [Module.Flat O B] (ψ₀ : B →ₐ[O] O) {N : ℕ} (hN : 1 ≤ N) {x y : specO O B ⟶ P.Gt} (hx : x ^ N = 1)
    (hy : y ^ N = 1) : ∃ (d : Cˣ) (u : Bˣ), ∀ ψ : B →ₐ[O] O,
      (weil P.A N (P.toA (ptMap ψ ≫ x)) (P.toA (ptMap ψ ≫ y)) : C) = d * algebraMap O C (ψ u) := by sorry
