-- Prove2me | Theorems.hex_80.hex_16.Thm_Formalism_L2_SG_BesselSplit_beOp_add_right
-- name    : Formalism.L2.SG.BesselSplit.beOp_add_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:31:22.42646+00:00
-- url     : https://prove2.me/theorems/80165b93-928a-597d-9544-17b788575ce3
-- title:
--   Bessel Split: be Op add right
-- statement:
--   The Bessel Split construction uses the be Op add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/BesselSplit.lean#L123-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/BesselSplit.lean#L123-L128

import Mathlib
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_b4.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmoothTranslationMeasure_SmoothTranslate
import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.BesselSplit
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature MeasureTheory Finset
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]

theorem Formalism.L2.SG.BesselSplit.beOp_add_right (μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)) (σ : Mat k r → (H →L[ℂ] H))
    (π : Mat k r → (Vp →L[ℂ] Vp)) (ψ : Mat k r → ℂ) {v v₁' v₂' : H}
    (h₁ : Integrable (beInt σ π ψ v v₁') (μW.prod μN)) (h₂ : Integrable (beInt σ π ψ v v₂') (μW.prod μN)) :
    beOp μW μN σ π ψ v (v₁' + v₂') = beOp μW μN σ π ψ v v₁' + beOp μW μN σ π ψ v v₂' := by sorry
