-- Prove2me | Theorems.hex_8c.hex_38.Thm_P2M_GlobalTheory_PsCo_PcEF_PolynomialCoefficientDerivedAction_d__of_wt_97cb2731a3b7
-- name    : P2M_GlobalTheory_PsCo_PcEF_PolynomialCoefficientDerivedAction_d__of_wt_97cb2731a3b7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:51:23.301177+00:00
-- url     : https://prove2.me/theorems/8c38fff1-399e-5313-b57f-2d086ba69d12
-- title:
--   P2 M Global Theory Ps Co Pc EF Polynomial Coefficient Derived Action d  of wt 97cb2731a3b7: P2 M Global Theory Ps Co Pc EF Polynomial Coefficient Derived Action d  of wt 97cb2731a3b7
-- statement:
--   The P2 M Global Theory Ps Co Pc EF Polynomial Coefficient Derived Action d  of wt 97cb2731a3b7 construction uses the P2 M Global Theory Ps Co Pc EF Polynomial Coefficient Derived Action d  of wt 97cb2731a3b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyCoefIrrepHasDerivedAction.lean#L107-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyCoefIrrepHasDerivedAction.lean#L107-L149

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_2f.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_URepCompRed
import Definitions.hex_d3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyCoefIrrepHasDerivedAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.PolynomialCoefficientDerivedAction
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (τ : KG ε →* unitary (H →L[ℂ] H))
  (dτ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (H →L[ℂ] H))
  (hder : ∀ X, inK ε X → ∀ γ : ℝ → KG ε,
    (∀ t : ℝ, toMK (γ t) = NormedSpace.exp ((t : ℂ) • X)) →
      HasDerivAt (fun t => ((τ (γ t) : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) (dτ X) 0)
  (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
  (hσ : ∀ g : KG ε, σ (toMK g) = ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H))
include hder hσ

theorem P2M_GlobalTheory_PsCo_PcEF_PolynomialCoefficientDerivedAction_d__of_wt_97cb2731a3b7 {μ : Fin n → ℝ} {v : H}
    (hv : Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) σ μ v) (a : Fin n) :
    dτ (Matrix.single a a 1) v = ((μ a : ℝ) : ℂ) • v := by sorry

alias «GlobalTheory».«PsCo».«PcEF».«PolynomialCoefficientDerivedAction».«dτ_of_wt» := P2M_GlobalTheory_PsCo_PcEF_PolynomialCoefficientDerivedAction_d__of_wt_97cb2731a3b7
