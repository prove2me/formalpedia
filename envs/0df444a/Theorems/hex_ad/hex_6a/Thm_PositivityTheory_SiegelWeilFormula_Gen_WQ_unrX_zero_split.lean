-- Prove2me | Theorems.hex_ad.hex_6a.Thm_PositivityTheory_SiegelWeilFormula_Gen_WQ_unrX_zero_split
-- name    : PositivityTheory.SiegelWeilFormula.Gen.WQ.unrX_zero_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:02:15.813559+00:00
-- url     : https://prove2.me/theorems/ad6a1f2e-34c6-53ab-a9c3-7369933ad84c
-- title:
--   WQ: unr X zero split
-- statement:
--   The WQ construction uses the unr X zero split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/MulDivCancelOfEq.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/MulDivCancelOfEq.lean#L19-L36

import Definitions.hex_07.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_LamTendsto
import Definitions.hex_77.hex_59.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_MulDivCancelOfEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gen.WQ
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter PositivityTheory.SiegelWeilFormula.Gen.W
open scoped TensorProduct Matrix Topology Classical

theorem PositivityTheory.SiegelWeilFormula.Gen.WQ.unrX_zero_split (m : ℕ) (c : ℂ) (hc : c ^ 2 = 1) (q : ℕ) (hne : 1 - c / q ≠ 0) :
    unrX (m + 1) (m + 1) c q 0 / (1 - c / q) =
      ∏ i : Fin m, (1 - c ^ (((m + 1 - (i : ℕ) : ℕ)) : ℤ) * (q : ℂ) ^ (-(((m + 1 - (i : ℕ) : ℕ)) : ℂ))) := by sorry
