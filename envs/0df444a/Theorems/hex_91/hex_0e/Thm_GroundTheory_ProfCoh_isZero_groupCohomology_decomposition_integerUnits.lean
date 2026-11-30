-- Prove2me | Theorems.hex_91.hex_0e.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_decomposition_integerUnits
-- name    : GroundTheory.ProfCoh.isZero_groupCohomology_decomposition_integerUnits
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:51:37.732164+00:00
-- url     : https://prove2.me/theorems/910e49db-9917-5ae9-8857-10c21d62cf24
-- title:
--   Prof Coh: is Zero group Cohomology decomposition integer Units
-- statement:
--   The Prof Coh construction uses the is Zero group Cohomology decomposition integer Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/Unramified.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/Unramified.lean#L20-L28

import Mathlib
import Definitions.hex_f5.hex_08.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrand
import Definitions.hex_cf.hex_8f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_Unramified
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_22.hex_2a.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Unramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits IsDedekindDomain NumberField GroundTheory.Global
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]
include v
open AdicLiesOver

theorem GroundTheory.ProfCoh.isZero_groupCohomology_decomposition_integerUnits
    (he : w.asIdeal.ramificationIdx (𝓞 K) = 1) {n : ℕ} (hn : 1 ≤ n) :
    IsZero (groupCohomology (Rep.ofMulDistribMulAction (MulAction.stabilizer Gal(L/K) w.asIdeal)
      (w.adicCompletionIntegers L)ˣ) n) := by sorry
