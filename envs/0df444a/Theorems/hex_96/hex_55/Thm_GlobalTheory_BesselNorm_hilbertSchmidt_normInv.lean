-- Prove2me | Theorems.hex_96.hex_55.Thm_GlobalTheory_BesselNorm_hilbertSchmidt_normInv
-- name    : GlobalTheory.BesselNorm.hilbertSchmidt_normInv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:40:46.187867+00:00
-- url     : https://prove2.me/theorems/965525da-0aad-5e85-b70f-e1ee74deaa84
-- title:
--   Bessel Norm: hilbert Schmidt norm Inv
-- statement:
--   The Bessel Norm construction uses the hilbert Schmidt norm Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HilbertSchmidtNormSubmulInvGeOne.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HilbertSchmidtNormSubmulInvGeOne.lean#L10-L12

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_bd.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HilbertSchmidtNormSubmulInvGeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix
open GlobalTheory GlobalTheory.BesselNorm

theorem GlobalTheory.BesselNorm.hilbertSchmidt_normInv : Formalism.FourierDecayAlt.ThreeDimData.NormInv := by sorry
