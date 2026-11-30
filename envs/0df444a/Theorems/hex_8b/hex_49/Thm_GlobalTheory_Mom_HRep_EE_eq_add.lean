-- Prove2me | Theorems.hex_8b.hex_49.Thm_GlobalTheory_Mom_HRep_EE_eq_add
-- name    : GlobalTheory.Mom.HRep.EE_eq_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:54:44.23326+00:00
-- url     : https://prove2.me/theorems/8b49dde2-0f9c-5734-ab60-fbe2b513adae
-- title:
--   HRep: EE eq add
-- statement:
--   The HRep construction uses the EE eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PrCloudAddPrNode.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PrCloudAddPrNode.lean#L61-L64

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
variable {k r : ℕ}
attribute [instance] Flag.nG Flag.iP

theorem GlobalTheory.Mom.HRep.EE_eq_add (A : HRep k r) (P : Mat k r) (x : Idx k r 1 → A.H) : A.EE P x = A.EEd P x + A.EEo P x := by sorry
