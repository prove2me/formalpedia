-- Prove2me | Theorems.hex_a7.hex_80.Thm_GlobalTheory_EtC_Tr_splitSieve_mem
-- name    : GlobalTheory.EtC.Tr.splitSieve_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:32:45.584143+00:00
-- url     : https://prove2.me/theorems/a780a47c-a727-54eb-b472-5776b3fdff4a
-- title:
--   Tr: split Sieve mem
-- statement:
--   The Tr construction uses the split Sieve mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplittingSieveMemEtaleTopology.lean#L40-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplittingSieveMemEtaleTopology.lean#L40-L55

import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_73.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsFinitelyOverSchemeOfPullbackSndStatement
import Definitions.hex_95.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFibreFieldPointsCardLEOfIsFiniteIsAffineStatement
import Definitions.hex_2a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsEmptyOfFibreFieldPointsCardLEZeroStatement
import Definitions.hex_6a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsFinitelyOverSchemeOfIsEmptyPullbackStatement
import Definitions.hex_69.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemEtaleTopologyOfPullbackFiniteEtaleStatement
import Definitions.hex_38.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsPullbackSndOfSplitsDiagonalComplementStatement
import Definitions.hex_79.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibreFieldPointsCardLEDiagonalComplementSecondPrStatement
import Definitions.hex_53.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DiagonalComplementSecondProjectionIsFiniteEtaleStatement
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingSieveMemEtaleTopology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr

theorem GlobalTheory.EtC.Tr.splitSieve_mem : ∀ {Z X S : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [Etale f] (x : S ⟶ X),
    splitSieve f x ∈ Scheme.etaleTopology S := by sorry
