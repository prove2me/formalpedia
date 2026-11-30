-- Prove2me | Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
-- name    : GlobalTheory.TorsionForm.contrL_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:41:08.452057+00:00
-- url     : https://prove2.me/theorems/ae142649-042b-421f-9ee6-72335a6b6551
-- title:
--   Torsion Form: contr L apply
-- statement:
--   The Torsion Form construction uses the contr L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicConnectionAddSection.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicConnectionAddSection.lean#L36-L36

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm

theorem GlobalTheory.TorsionForm.contrL_apply {m : ℕ} (i : Fin m) (w : Ext m) : contrL i w = contr i w := by sorry

attribute [defeq] GlobalTheory.TorsionForm.contrL_apply
