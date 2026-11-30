-- Prove2me | Theorems.hex_60.hex_a9.Thm_GlobalTheory_KapBes_smMap_sum
-- name    : GlobalTheory.KapBes.smMap_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:16:15.160131+00:00
-- url     : https://prove2.me/theorems/60a91222-be6c-5245-8efc-b9a424e3e77c
-- title:
--   Kap Bes: sm Map sum
-- statement:
--   The Kap Bes construction uses the sm Map sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSumDecomposition.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSumDecomposition.lean#L41-L50

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_3e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothMapsClosureStatement
import Definitions.hex_f5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSumDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.KapBes
variable {k r : ℕ}

theorem GlobalTheory.KapBes.smMap_sum {R R' : Rep k r}
    (hl : ∀ (T T' : R.H → R'.H) (a : ℂ), SmMap R R' T → SmMap R R' T' → SmMap R R' (fun v => a • T v + T' v))
    {ι : Type} (s : Finset ι) (a : ι → ℂ) (T : ι → R.H → R'.H) (hT : ∀ i, SmMap R R' (T i)) :
    SmMap R R' (fun v => ∑ i ∈ s, a i • T i v) := by sorry
