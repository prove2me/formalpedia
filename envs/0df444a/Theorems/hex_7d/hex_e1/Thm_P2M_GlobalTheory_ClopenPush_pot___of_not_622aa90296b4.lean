-- Prove2me | Theorems.hex_7d.hex_e1.Thm_P2M_GlobalTheory_ClopenPush_pot___of_not_622aa90296b4
-- name    : P2M_GlobalTheory_ClopenPush_pot___of_not_622aa90296b4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:36:21.840588+00:00
-- url     : https://prove2.me/theorems/7de1a594-8173-5a01-a73c-3f52e9db23b5
-- title:
--   P2 M Global Theory Clopen Push pot   of not 622aa90296b4: P2 M Global Theory Clopen Push pot   of not 622aa90296b4
-- statement:
--   The P2 M Global Theory Clopen Push pot   of not 622aa90296b4 construction uses the P2 M Global Theory Clopen Push pot   of not 622aa90296b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSecOfNot.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSecOfNot.lean#L68-L71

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

theorem P2M_GlobalTheory_ClopenPush_pot___of_not_622aa90296b4 {x : X} (hx : x ∉ range u) (z : X) : (pot u hu hc P).φ x z = 0 := by sorry

alias «GlobalTheory».«ClopenPush».«pot_φ_of_not» := P2M_GlobalTheory_ClopenPush_pot___of_not_622aa90296b4
