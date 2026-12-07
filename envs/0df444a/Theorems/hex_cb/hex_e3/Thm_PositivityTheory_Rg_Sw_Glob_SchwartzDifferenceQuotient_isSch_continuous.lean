-- Prove2me | Theorems.hex_cb.hex_e3.Thm_PositivityTheory_Rg_Sw_Glob_SchwartzDifferenceQuotient_isSch_continuous
-- name    : PositivityTheory.Rg.Sw.Glob.SchwartzDifferenceQuotient.isSch_continuous
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:44:01.77716+00:00
-- url     : https://prove2.me/theorems/cbe34f6d-619c-5bb0-86bb-dbdc03749804
-- title:
--   Schwartz Difference Quotient: is Sch continuous
-- statement:
--   The Schwartz Difference Quotient construction uses the is Sch continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DifferenceQuotientIsometryExchange.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DifferenceQuotientIsometryExchange.lean#L26-L28

import Definitions.hex_d9.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DifferenceQuotientIsometryExchangeAlt
import Definitions.hex_fa.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DifferenceQuotientIsometryExchange
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.SchwartzDifferenceQuotient
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.SchwartzDifferenceQuotient.isSch_continuous {f : (Fin m → Fin n → ℂ) → ℂ} (hf : IsSch f) : Continuous f := by sorry
