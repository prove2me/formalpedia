-- Prove2me | Theorems.hex_a5.hex_79.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_avg_sub
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.avg_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:34:21.160138+00:00
-- url     : https://prove2.me/theorems/a579f262-7f69-56dd-bbb7-c2c2286d58ea
-- title:
--   IL: avg sub
-- statement:
--   The IL construction uses the avg sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PIopNorm.lean#L125-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PIopNorm.lean#L125-L151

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.avg_sub {M La : AddSubgroup (VC D N N')} [Countable La] [Countable M] (hle : M ≤ La)
    [Finite (La ⧸ M.addSubgroupOf La)] {s t : Set (VC D N N')}
    (hs : IsAddFundamentalDomain La s volume) (ht : IsAddFundamentalDomain M t volume)
    (f : VC D N N' → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfc : Continuous f)
    (hper : ∀ g ∈ La, ∀ x, f (x + g) = f x) :
    ⨍ x in t, f x = ⨍ x in s, f x := by sorry
