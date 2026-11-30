-- Prove2me | Theorems.hex_57.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_FreeQuotientRank_finite_mulSupport_emb
-- name    : ReciprocityTheory.ChartRestriction.G.FreeQuotientRank.finite_mulSupport_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T10:21:57.65133+00:00
-- url     : https://prove2.me/theorems/57e41d28-4a89-4028-b151-b67d09942dc4
-- title:
--   Free Quotient Rank: finite mul Support emb
-- statement:
--   The Free Quotient Rank construction uses the finite mul Support emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/Rationality/GlobQuotH.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/Rationality/GlobQuotH.lean#L35-L42

import Definitions.hex_a7.hex_25.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_GlobSt
import Definitions.hex_49.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_Hadamard
import Definitions.hex_68.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_GlobQuotH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K]

theorem ReciprocityTheory.ChartRestriction.G.FreeQuotientRank.finite_mulSupport_emb {x : K} (hx : x ≠ 0) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) => ‖FinitePlace.embedding v x‖).Finite := by sorry
