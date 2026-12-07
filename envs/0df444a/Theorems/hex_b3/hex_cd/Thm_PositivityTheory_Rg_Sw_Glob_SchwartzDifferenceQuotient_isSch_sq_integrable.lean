-- Prove2me | Theorems.hex_b3.hex_cd.Thm_PositivityTheory_Rg_Sw_Glob_SchwartzDifferenceQuotient_isSch_sq_integrable
-- name    : PositivityTheory.Rg.Sw.Glob.SchwartzDifferenceQuotient.isSch_sq_integrable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:44:08.114573+00:00
-- url     : https://prove2.me/theorems/b3cdfd68-2109-5eaa-96c7-6dd6e94d0a43
-- title:
--   Schwartz Difference Quotient: is Sch sq integrable
-- statement:
--   The Schwartz Difference Quotient construction uses the is Sch sq integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DifferenceQuotientIsometryExchange.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DifferenceQuotientIsometryExchange.lean#L30-L33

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

theorem PositivityTheory.Rg.Sw.Glob.SchwartzDifferenceQuotient.isSch_sq_integrable {f : (Fin m → Fin n → ℂ) → ℂ} (hf : IsSch f) :
    Integrable (fun u => ‖f u‖ ^ 2) := by sorry
