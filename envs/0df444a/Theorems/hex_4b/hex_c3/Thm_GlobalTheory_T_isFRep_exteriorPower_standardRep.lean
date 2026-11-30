-- Prove2me | Theorems.hex_4b.hex_c3.Thm_GlobalTheory_T_isFRep_exteriorPower_standardRep
-- name    : GlobalTheory.T.isFRep_exteriorPower_standardRep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:40:38.342133+00:00
-- url     : https://prove2.me/theorems/4bc39abd-a33d-5a35-a31d-0fc2faf65448
-- title:
--   T: is FRep exterior Power standard Rep
-- statement:
--   The T construction uses the is FRep exterior Power standard Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsFRepExteriorPowerStandardRepStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsFRepExteriorPowerStandardRepStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepExteriorPowerStandardRep
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_6d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepExteriorPowerStandardRepStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isFRep_exteriorPower_standardRep : ∀ (k r : ℕ) (l : ℕ), IsFRep (k := k) (r := r) (cmp l) (cmp l (Formalism.QuantumDeterminants.Hpk k r)) l := by sorry
