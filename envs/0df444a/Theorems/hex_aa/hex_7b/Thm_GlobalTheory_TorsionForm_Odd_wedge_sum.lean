-- Prove2me | Theorems.hex_aa.hex_7b.Thm_GlobalTheory_TorsionForm_Odd_wedge_sum
-- name    : GlobalTheory.TorsionForm.Odd.wedge_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:00:50.351097+00:00
-- url     : https://prove2.me/theorems/aa7b257d-5c10-4e11-afbb-77c6fdfe9022
-- title:
--   Odd: wedge sum
-- statement:
--   The Odd construction uses the wedge sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L65-L67

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticomm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Odd

theorem GlobalTheory.TorsionForm.Odd.wedge_sum {m : ℕ} (i : Fin m) {ι : Type} (s : Finset ι) (f : ι → Ext m) :
    wedge i (∑ a ∈ s, f a) = ∑ a ∈ s, wedge i (f a) := by sorry
