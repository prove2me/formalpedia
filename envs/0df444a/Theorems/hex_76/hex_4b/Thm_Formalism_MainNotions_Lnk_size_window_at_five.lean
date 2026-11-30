-- Prove2me | Theorems.hex_76.hex_4b.Thm_Formalism_MainNotions_Lnk_size_window_at_five
-- name    : Formalism.MainNotions.Lnk.size_window_at_five
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:53:39.516493+00:00
-- url     : https://prove2.me/theorems/764b8e5d-d9e8-563c-90d7-f2f290a59159
-- title:
--   Lnk: size window at five
-- statement:
--   The Lnk construction uses the size window at five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L1807-L1812
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L1807-L1812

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
open Formalism.BasicNotions
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.Lnk.size_window_at_five (P : ParameterChoice' D L) (sN : SizeN L) (sM : SizeM L) (sK : SizeK L)
    (hLa : 0 ≤ L.La ∧ L.La ≤ 2 * L.sc.x ^ L.sc.eps) (hv : 0 < D.host.v) (hw1 : 1 ≤ L.sc.w'' D.R.n)
    (hN : L.sc.x ^ (-L.sc.eps) ≤ (D.host.T2.card : ℝ) / D.R.n) (c6 : ℝ) (hX : XL L.sc c6) : Win_at L 5 c6 := by sorry
