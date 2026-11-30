-- Prove2me | Theorems.hex_c7.hex_7d.Thm_GlobalTheory_Proof_rational_unipotentRadical_mem_adelic_sub_one_map
-- name    : GlobalTheory.Proof.rational_unipotentRadical_mem_adelic.sub_one_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:40:07.341807+00:00
-- url     : https://prove2.me/theorems/c77db05b-4348-5a0f-b98f-47e407aed2e7
-- title:
--   rational unipotent Radical mem adelic: sub one map
-- statement:
--   The rational unipotent Radical mem adelic construction uses the sub one map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalUnipotentRadicalMemAdelic.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalUnipotentRadicalMemAdelic.lean#L11-L14

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpSetBaseChange
import Definitions.hex_3f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentRadicalMemAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.rational_unipotentRadical_mem_adelic

theorem GlobalTheory.Proof.rational_unipotentRadical_mem_adelic.sub_one_map {E A : Type} [Field E] [CommRing A] (ι : E →+* A) {n : ℕ}
    (g : Matrix (Fin n) (Fin n) E) : g.map ι - 1 = (g - 1).map ι := by sorry
