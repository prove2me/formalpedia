-- Prove2me | Theorems.hex_6b.hex_f0.Thm_GlobalTheory_DenSumPf_cE_sum_le
-- name    : GlobalTheory.DenSumPf.cE_sum_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:37:26.879345+00:00
-- url     : https://prove2.me/theorems/6bf0a903-5c8c-5107-b990-73c6ad8347e7
-- title:
--   Den Sum Pf: c E sum le
-- statement:
--   The Den Sum Pf construction uses the c E sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearCombinationLogBoundRealInequality.lean#L130-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearCombinationLogBoundRealInequality.lean#L130-L145

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_c5.hex_2a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunDen
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassC0PrimeNotExceptional
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_e2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearCombinationLogBoundRealInequality
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Finset
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (betaBound_vp cE_vp n_vp c_vp a0 delta_vp IsClassZetaVals)
open GlobalTheory GlobalTheory.DenSumPf

theorem GlobalTheory.DenSumPf.cE_sum_le (hZ : GlobalTheory.IndefiniteRowSideFullHecke.ZetaValueIdeals.ZetaDenominators) {E : Type} [Field E] [NumberField E] [IsCMField E] {s : ℕ}
    (hs : 1 ≤ s) (h16 : 16 ≤ Module.finrank ℚ (maximalRealSubfield E) * (2 * s))
    {z : ClassGroup (GlobalTheory.CMVal.OF E) → ℚ} (hz : IsClassZetaVals (2 * s) z) (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) :
    ∑ l ∈ S, (cE_vp l z : ℝ) * Real.log l ≤ ((Module.finrank ℚ (maximalRealSubfield E) * (2 * s) : ℕ) : ℝ) *
      Real.log (((Module.finrank ℚ (maximalRealSubfield E) * (2 * s) : ℕ) : ℝ) + 1) := by sorry
