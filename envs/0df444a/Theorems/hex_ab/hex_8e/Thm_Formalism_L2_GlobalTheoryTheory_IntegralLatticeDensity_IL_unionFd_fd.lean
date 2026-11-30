-- Prove2me | Theorems.hex_ab.hex_8e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_unionFd_fd
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.unionFd_fd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:08:49.958673+00:00
-- url     : https://prove2.me/theorems/ab8e28b5-3921-5547-8b72-ed0dcbcf8df6
-- title:
--   IL: union Fd fd
-- statement:
--   The IL construction uses the union Fd fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PIopNorm.lean#L39-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PIopNorm.lean#L39-L95

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.unionFd_fd {M La : AddSubgroup (VC D N N')} (hle : M ≤ La)
    [Finite (La ⧸ M.addSubgroupOf La)] {s : Set (VC D N N')}
    (hs : IsAddFundamentalDomain La s volume) :
    IsAddFundamentalDomain M (unionFd M La s) volume := by sorry
