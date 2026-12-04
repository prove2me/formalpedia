-- Prove2me | Theorems.hex_97.hex_9d.Thm_PositivityTheory_SiegelWeilFormula_Gen_WL_count
-- name    : PositivityTheory.SiegelWeilFormula.Gen.WL.count
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:29:00.039495+00:00
-- url     : https://prove2.me/theorems/979d7762-19ee-58a2-a454-60bf64bd27cd
-- title:
--   WL: count
-- statement:
--   The WL construction uses the count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerLowRank/AnalyticAtUpdateZero.lean#L61-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerLowRank/AnalyticAtUpdateZero.lean#L61-L82

import Definitions.hex_e6.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenLowOf
import Definitions.hex_ff.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_UnrPDifferentiable
import Definitions.hex_13.hex_67.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerLowRank_AnalyticAtUpdateZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gen.WL
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter
open scoped TensorProduct Matrix Topology

theorem PositivityTheory.SiegelWeilFormula.Gen.WL.count (c d M n : ℕ) (hd : 1 ≤ d) (h : M < n) :
    (∑ i : Fin n, (if 1 ≤ (M : ℤ) - ((i : ℕ) : ℤ) then 0 else if (M : ℤ) - ((i : ℕ) : ℤ) = 0 then c + d - 1 else d)) + 1
      = d * (n - M) + c := by sorry
