-- Prove2me | Theorems.hex_4e.hex_59.Thm_Formalism_L2_SG_BesselSplit_beOp_smul_right
-- name    : Formalism.L2.SG.BesselSplit.beOp_smul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:30:05.084683+00:00
-- url     : https://prove2.me/theorems/4e59193c-a11b-54b2-8d54-88b41444ecd2
-- title:
--   Bessel Split: be Op smul right
-- statement:
--   The Bessel Split construction uses the be Op smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/BesselSplit.lean#L130-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/BesselSplit.lean#L130-L134

import Mathlib
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_b4.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmoothTranslationMeasure_SmoothTranslate
import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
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

theorem Formalism.L2.SG.BesselSplit.beOp_smul_right (μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)) (σ : Mat k r → (H →L[ℂ] H))
    (π : Mat k r → (Vp →L[ℂ] Vp)) (ψ : Mat k r → ℂ) (a : ℂ) (v v' : H) :
    beOp μW μN σ π ψ v (a • v') = star a • beOp μW μN σ π ψ v v' := by sorry
