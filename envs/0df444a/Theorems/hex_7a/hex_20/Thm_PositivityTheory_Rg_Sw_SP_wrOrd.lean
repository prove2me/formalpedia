-- Prove2me | Theorems.hex_7a.hex_20.Thm_PositivityTheory_Rg_Sw_SP_wrOrd
-- name    : PositivityTheory.Rg.Sw.SP.wrOrd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:32:42.563156+00:00
-- url     : https://prove2.me/theorems/7a209c9d-4f6e-5baf-a8f0-4f8f895a0fb9
-- title:
--   SP: wr Ord
-- statement:
--   The SP construction uses the wr Ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MinorFormulas/SPrime.lean#L6-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MinorFormulas/SPrime.lean#L6-L6

import Definitions.hex_c1.hex_d0.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_SPrimeOfMinor
import Definitions.hex_c8.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_MinorFormula
import Definitions.hex_4f.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_SPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.SP

theorem PositivityTheory.Rg.Sw.SP.wrOrd : PositivityTheory.SiegelWeilFormula.Gen.WROrd := by sorry
