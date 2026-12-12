-- Prove2me | Theorems.hex_a0.hex_58.Thm_Formalism_MainNotions_TraceSpectra_restChain
-- name    : Formalism.MainNotions.TraceSpectra.restChain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:39:27.807582+00:00
-- url     : https://prove2.me/theorems/a058ca7f-7585-5939-8bcb-3940ec80867e
-- title:
--   Trace Spectra: rest Chain
-- statement:
--   The Trace Spectra construction uses the rest Chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AevalValuation.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AevalValuation.lean#L9-L11

import Definitions.hex_ce.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_MemSupportedOf
import Definitions.hex_f3.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_ValGen
import Definitions.hex_2a.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_PhMonomialMul
import Definitions.hex_c5.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_GeZSum
import Definitions.hex_2f.hex_65.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients
import Definitions.hex_bb.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.TraceSpectra

theorem Formalism.MainNotions.TraceSpectra.restChain : Formalism.MainNotions.PairMembershipBlocks.RestChain := by sorry
