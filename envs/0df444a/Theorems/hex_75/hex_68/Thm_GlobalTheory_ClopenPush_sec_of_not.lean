-- Prove2me | Theorems.hex_75.hex_68.Thm_GlobalTheory_ClopenPush_sec_of_not
-- name    : GlobalTheory.ClopenPush.sec_of_not
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:29:13.755294+00:00
-- url     : https://prove2.me/theorems/75687f75-24a2-5a3b-8f49-b6d946123ca4
-- title:
--   Clopen Push: sec of not
-- statement:
--   The Clopen Push construction uses the sec of not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSecOfNot.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSecOfNot.lean#L81-L83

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
omit [TopologicalSpace X] [TopologicalSpace Y]

theorem GlobalTheory.ClopenPush.sec_of_not {x : X} (hx : x ∉ range u) (z : X) : sec u s x z = 0 := by sorry
