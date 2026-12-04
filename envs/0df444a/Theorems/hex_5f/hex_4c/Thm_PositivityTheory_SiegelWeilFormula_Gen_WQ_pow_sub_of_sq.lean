-- Prove2me | Theorems.hex_5f.hex_4c.Thm_PositivityTheory_SiegelWeilFormula_Gen_WQ_pow_sub_of_sq
-- name    : PositivityTheory.SiegelWeilFormula.Gen.WQ.pow_sub_of_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:02:56.256517+00:00
-- url     : https://prove2.me/theorems/5f4c86fd-66ea-5258-9ec1-9245d8b8466d
-- title:
--   WQ: pow sub of sq
-- statement:
--   The WQ construction uses the pow sub of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/MulDivCancelOfEq.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/MulDivCancelOfEq.lean#L10-L14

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

theorem PositivityTheory.SiegelWeilFormula.Gen.WQ.pow_sub_of_sq (c : ℂ) (hc : c ^ 2 = 1) (N i : ℕ) (hi : i ≤ N) :
    c ^ (N + i) = c ^ (((N - i : ℕ) : ℤ)) := by sorry
