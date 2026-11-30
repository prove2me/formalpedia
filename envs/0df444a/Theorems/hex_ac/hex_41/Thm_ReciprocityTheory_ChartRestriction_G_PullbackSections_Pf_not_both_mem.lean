-- Prove2me | Theorems.hex_ac.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_not_both_mem
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.not_both_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:08:11.073804+00:00
-- url     : https://prove2.me/theorems/ac412514-45ad-5706-92b4-0d2158098147
-- title:
--   Pf: not both mem
-- statement:
--   The Pf construction uses the not both mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/PlaceBoundOwnPrimeOf.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/PlaceBoundOwnPrimeOf.lean#L9-L21

import Definitions.hex_32.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIntegralUnramified
import Definitions.hex_83.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PlaceBoundOwnPrimeOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.not_both_mem {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) {a b : ℕ}
    (hab : Nat.Coprime a b) (ha : (a : 𝓞 K) ∈ la.asIdeal) (hb : (b : 𝓞 K) ∈ la.asIdeal) : False := by sorry
