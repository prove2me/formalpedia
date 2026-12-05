-- Prove2me | Theorems.hex_b4.hex_e8.Thm_GlobalTheory_SepReal_PowDec_gap_ok
-- name    : GlobalTheory.SepReal.PowDec.gap_ok
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:52:26.018466+00:00
-- url     : https://prove2.me/theorems/b4e802f4-131b-5107-bbe0-9d92b43fc042
-- title:
--   Pow Dec: gap ok
-- statement:
--   The Pow Dec construction uses the gap ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowestKtypeCoefficientExplicitPowerDecay.lean#L100-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowestKtypeCoefficientExplicitPowerDecay.lean#L100-L110

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_d3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeDecayGapOfCompressionFormulaGap
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeCompressionFormulaOfStrictLowestKType
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_7f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKtypeCoefficientExplicitPowerDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.PowDec

theorem GlobalTheory.SepReal.PowDec.gap_ok {m : ℕ} (hm : 1 ≤ m) (ε : Fin m → Bool) :
    120 * (m : ℝ) * ((GlobalTheory.Count.rkR ε : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ 1000 * (m : ℝ) ^ 3 := by sorry
