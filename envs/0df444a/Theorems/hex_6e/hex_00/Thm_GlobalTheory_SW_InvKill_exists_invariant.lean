-- Prove2me | Theorems.hex_6e.hex_00.Thm_GlobalTheory_SW_InvKill_exists_invariant
-- name    : GlobalTheory.SW.InvKill.exists_invariant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:46:55.37425+00:00
-- url     : https://prove2.me/theorems/6e00e67f-e42a-5a88-891a-d243e54f03da
-- title:
--   Inv Kill: exists invariant
-- statement:
--   The Inv Kill construction uses the exists invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/InvariantPolyDerivKillsDoubledHeatSolution.lean#L261-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/InvariantPolyDerivKillsDoubledHeatSolution.lean#L261-L287

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolynomialEqAevalPairingsStatement
import Definitions.hex_38.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivPairingEqZeroOfIsHeatStatement
import Definitions.hex_a6.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolyDerivKillsDoubledHeatSolution
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.InvKill
noncomputable section
open MvPolynomial
variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] {n r g p q : ℕ}

theorem GlobalTheory.SW.InvKill.exists_invariant (idx : Fin g ≃ T × Fin r) (ρ : Fin q ⊕ Fin p → Fin r)
    (NA NB : T → Bool → Fin r → Fin r → ℂ)
    (hA : ∀ τ i c, NA τ (!i.isLeft) c (ρ i) = 0) (hB : ∀ τ i c, NB τ (!i.isRight) c (ρ i) = 0)
    {P : J → Harm.Poly ℂ T q p (Fin n)} (hP : InvFam P) (c : T → ℂ)
    (M : T → Matrix (Fin r) (Fin r) ℂ) (d : Harm.Var T q p (Fin n) → Fin n → Fin g → ℂ)
    (hd : ∀ t i k, d (t, i, k) = Pi.single k (Pi.single (idx.symm (t, ρ i)) 1)) :
    ∃ R : MvPolynomial (Ell T n r) ℂ,
      (∀ u : T → Matrix (Fin n) (Fin n) ℂ, (∀ t, u t ∈ Matrix.unitaryGroup (Fin n) ℂ) →
        ∀ y, eval (act (uc u) y) R = eval y R) ∧
      ∀ F : (Ell T n r → ℂ) → ℂ, Differentiable ℂ F →
        ∑ j, polyDeriv (P j) d (fun z => polyDeriv (barP (P j)) d (fun w =>
          gauss c M (lift idx NA z + lift idx NB w) * F (lift idx NA z + lift idx NB w)) 0) 0 =
        polyDeriv R (crdDir _) F 0 := by sorry
