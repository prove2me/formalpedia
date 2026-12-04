-- Prove2me | Theorems.hex_9e.hex_dc.Thm_GlobalTheory_Mass_LineMass_sum_encard_fibre_le
-- name    : GlobalTheory.Mass.LineMass.sum_encard_fibre_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:07:23.200334+00:00
-- url     : https://prove2.me/theorems/9edc3e59-e4db-59c4-914b-cbde923cebb1
-- title:
--   Line Mass: sum encard fibre le
-- statement:
--   The Line Mass construction uses the sum encard fibre le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TotalMassIntegralLatticesBoundedDetLine.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TotalMassIntegralLatticesBoundedDetLine.lean#L12-L26

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassIntegralLatticesDiscriminantOrderLe
import Definitions.hex_3c.hex_b1.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_IdealsOfNormEqIndexSet
import Definitions.hex_d4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotalMassIntegralLatticesBoundedDetLine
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
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.LineMass

theorem GlobalTheory.Mass.LineMass.sum_encard_fibre_le {α ι : Type*} (S : Set α) (f : α → ι) (s : Finset ι) :
    ∑ n ∈ s, (S ∩ {a | f a = n}).encard ≤ (S ∩ {a | f a ∈ s}).encard := by sorry
