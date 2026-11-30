-- Prove2me | Theorems.hex_7b.hex_04.Thm_GlobalTheory_KapBes_smMap_zero
-- name    : GlobalTheory.KapBes.smMap_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:16:05.407132+00:00
-- url     : https://prove2.me/theorems/7b04dc20-c6eb-5b3b-838e-345bbe81ba6b
-- title:
--   Kap Bes: sm Map zero
-- statement:
--   The Kap Bes construction uses the sm Map zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSumDecomposition.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSumDecomposition.lean#L21-L25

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

theorem GlobalTheory.KapBes.smMap_zero (R R' : Rep k r) : SmMap R R' (fun _ => 0) := by sorry
