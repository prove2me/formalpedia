-- Prove2me | Theorems.hex_51.hex_5a.Thm_GlobalTheory_EtC_Tr_splits_of_splitSieve
-- name    : GlobalTheory.EtC.Tr.splits_of_splitSieve
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:05.43362+00:00
-- url     : https://prove2.me/theorems/515a66c1-a332-5972-8689-c6c599175b10
-- title:
--   Tr: splits of split Sieve
-- statement:
--   The Tr construction uses the splits of split Sieve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsUniqueIsTransfer.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsUniqueIsTransfer.lean#L17-L22

import Mathlib
import Definitions.hex_72.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoveringOfForallMem
import Definitions.hex_e1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeHomExtOfCoveringStatement
import Definitions.hex_5f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingSieveMemEtaleTopologyStatement
import Definitions.hex_81.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitByBaseChangeStatement
import Definitions.hex_17.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeHomGlueOfCoveringStatement
import Definitions.hex_e7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeSheafSumSectionsEqOfTwoSplittingsStatement
import Definitions.hex_be.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueIsTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr
variable (R : Type) [CommRing R]

theorem GlobalTheory.EtC.Tr.splits_of_splitSieve {Z X S V : Scheme.{0}} {f : Z ⟶ X} {x : S ⟶ X} {v : V ⟶ S} (hv : splitSieve f x v) :
    Splits f (v ≫ x) := by sorry
