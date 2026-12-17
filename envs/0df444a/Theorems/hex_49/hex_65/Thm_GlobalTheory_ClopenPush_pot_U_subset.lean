-- Prove2me | Theorems.hex_49.hex_65.Thm_GlobalTheory_ClopenPush_pot_U_subset
-- name    : GlobalTheory.ClopenPush.pot_U_subset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:36:52.483485+00:00
-- url     : https://prove2.me/theorems/4965d255-68ce-584e-8205-8b3d7935942b
-- title:
--   Clopen Push: pot U subset
-- statement:
--   The Clopen Push construction uses the pot U subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSecOfNot.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSecOfNot.lean#L59-L62

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSecOfNot
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open Set Topology
open ReciprocityTheory.AnForm.M (LocPot)
open GlobalTheory GlobalTheory.ClopenPush
open scoped Classical
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (u : Y → X)
variable {u}
variable (hu : IsOpenEmbedding u) (hc : IsClosed (range u)) (P : LocPot Y) (s : Y → Y → ℂ)

theorem GlobalTheory.ClopenPush.pot_U_subset {x : X} (hx : x ∈ range u) : (pot u hu hc P).U x ⊆ range u := by sorry
