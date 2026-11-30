-- Prove2me | Theorems.hex_5c.hex_0a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_vol_unionFd
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.vol_unionFd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:20:53.312775+00:00
-- url     : https://prove2.me/theorems/5c0a50f7-b3c0-5d88-a629-e9af1bc797d6
-- title:
--   IL: vol union Fd
-- statement:
--   The IL construction uses the vol union Fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PIopNorm.lean#L115-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PIopNorm.lean#L115-L123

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.vol_unionFd {M La : AddSubgroup (VC D N N')} [Countable La]
    [Fintype (La ⧸ M.addSubgroupOf La)]
    {s : Set (VC D N N')} (hs : IsAddFundamentalDomain La s volume) :
    volume (unionFd M La s) = (Fintype.card (La ⧸ M.addSubgroupOf La) : ℝ≥0∞) * volume s := by sorry
