-- Prove2me | Theorems.hex_72.hex_09.Thm_GlobalTheory_Mass_Hyperplane_cj_mem_hcompl
-- name    : GlobalTheory.Mass.Hyperplane.cj_mem_hcompl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T05:55:11.033962+00:00
-- url     : https://prove2.me/theorems/720953f0-3621-4ddf-8bd6-10254460b471
-- title:
--   Hyperplane: cj mem hcompl
-- statement:
--   The Hyperplane construction uses the cj mem hcompl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StarMemLocR.lean#L192-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StarMemLocR.lean#L192-L196

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Hyperplane
variable {K : Type} [Field K] [StarRing K]

theorem GlobalTheory.Mass.Hyperplane.cj_mem_hcompl {P : Ideal (𝓞 K)} (hP : P.IsPrime) {s : 𝓞 K} (hs : s ∈ hcompl (K := K) P) :
    cj K s ∈ hcompl (K := K) P := by sorry
