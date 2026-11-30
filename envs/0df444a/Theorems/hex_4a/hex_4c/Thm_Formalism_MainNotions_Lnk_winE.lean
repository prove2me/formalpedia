-- Prove2me | Theorems.hex_4a.hex_4c.Thm_Formalism_MainNotions_Lnk_winE
-- name    : Formalism.MainNotions.Lnk.winE
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:01:04.667606+00:00
-- url     : https://prove2.me/theorems/4a4c5d37-dcae-4720-9091-8d1ffbd8b470
-- title:
--   Lnk: win E
-- statement:
--   The Lnk construction uses the win E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L1628-L1678
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L1628-L1678

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.Lnk.winE (sN : SizeN L) (sQD : SizeQD L) (h3 : 3 ≤ L.sc.x)
    (hE5 : L.sc.x ^ (5 : ℝ) ≤ Real.exp (1 / 2 * L.sc.x ^ L.sc.eps))
    (hE6 : 2 ≤ L.sc.x ^ (L.sc.eps - (L.sc.eps / 5 + szTh L))) :
    0 ≤ L.La ∧ L.La ≤ 2 * L.sc.x ^ L.sc.eps := by sorry
