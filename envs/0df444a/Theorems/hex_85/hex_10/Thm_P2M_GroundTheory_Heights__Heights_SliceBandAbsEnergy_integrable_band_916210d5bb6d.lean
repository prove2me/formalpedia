-- Prove2me | Theorems.hex_85.hex_10.Thm_P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_integrable_band_916210d5bb6d
-- name    : P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_integrable_band_916210d5bb6d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:35:46.684458+00:00
-- url     : https://prove2.me/theorems/851006ad-de73-5c10-b40e-7ab18f0078eb
-- title:
--   P2 M Ground Theory Heights  Heights Slice Band Abs Energy integrable band 916210d5bb6d: P2 M Ground Theory Heights  Heights Slice Band Abs Energy integrable band 916210d5bb6d
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Band Abs Energy integrable band 916210d5bb6d construction uses the P2 M Ground Theory Heights  Heights Slice Band Abs Energy integrable band 916210d5bb6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBandAbsEnergy.lean#L83-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBandAbsEnergy.lean#L83-L182

import Mathlib
import Definitions.hex_c8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceTubeBandAbsEnergy
import Definitions.hex_e4.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandEnergy
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_8f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandAbsEnergy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceBandAbsEnergy
variable {n e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_integrable_band_916210d5bb6d (hLI : LogIntegrable.Statement) (h : HermNorm n)
    {J : Ideal (MvPolynomial (Fin n) ℂ)} {u ℓ : Fin n → ℂ} {A : Matrix (Fin (e + 1)) (Fin n) ℂ}
    (hprime : (J ⊔ Ideal.span {linForm ℓ - 1}).IsPrime)
    (hdim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ (J ⊔ Ideal.span {linForm ℓ - 1})) = (e + 1 : ℕ))
    (hAp : IsFiniteProjection (J ⊔ Ideal.span {linForm ℓ - 1}) A)
    (huS : linForm u ∉ J ⊔ Ideal.span {linForm ℓ - 1}) (a b : ℝ) :
    Integrable (chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A
        (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
          {y | a ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b}.indicator (fun _ => 1) x)
        (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x))) ∧
    Integrable (chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A
        (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
          {y | a ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b}.indicator (fun _ => 1) x *
            Real.log (h.dualNorm x))
        (fun _ x => Real.log (h.dualNorm x))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceBandAbsEnergy».«integrable_band» := P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_integrable_band_916210d5bb6d
