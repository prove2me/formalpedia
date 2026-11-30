-- Prove2me | Theorems.hex_d2.hex_29.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_log_const_poly_fifth_le
-- name    : Formalism.MainNotions.DIV.Proofs.HHParts.log_const_poly_fifth_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:20:42.851566+00:00
-- url     : https://prove2.me/theorems/d2295305-4972-55e5-befa-85df699d8a7f
-- title:
--   HHParts: log const poly fifth le
-- statement:
--   The HHParts construction uses the log const poly fifth le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.lean#L654-L665
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.lean#L654-L665

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}

theorem Formalism.MainNotions.DIV.Proofs.HHParts.log_const_poly_fifth_le (c : ℝ) (hc1 : 1 ≤ c) (hc2 : c ≤ 11) :
    Real.log (c * szPol L ^ 5 * L.sc.b) ≤ 16 * szPol L := by sorry
