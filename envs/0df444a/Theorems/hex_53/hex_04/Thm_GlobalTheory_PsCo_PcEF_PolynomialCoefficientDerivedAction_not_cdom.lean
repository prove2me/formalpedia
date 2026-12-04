-- Prove2me | Theorems.hex_53.hex_04.Thm_GlobalTheory_PsCo_PcEF_PolynomialCoefficientDerivedAction_not_cdom
-- name    : GlobalTheory.PsCo.PcEF.PolynomialCoefficientDerivedAction.not_cdom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:41:55.4172+00:00
-- url     : https://prove2.me/theorems/5304bcb1-abe5-584f-9aaf-4cbc5a98b5f2
-- title:
--   Polynomial Coefficient Derived Action: not cdom
-- statement:
--   The Polynomial Coefficient Derived Action construction uses the not cdom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyCoefIrrepHasDerivedAction.lean#L18-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyCoefIrrepHasDerivedAction.lean#L18-L45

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

theorem GlobalTheory.PsCo.PcEF.PolynomialCoefficientDerivedAction.not_cdom {Λ : Fin n → ℝ} {a b : Fin n} (hab : a < b) :
    ¬ Formalism.MainNotions.S.CDom ε (Λ + Pi.single a 1 - Pi.single b 1) Λ := by sorry
