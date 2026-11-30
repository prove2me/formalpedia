-- Prove2me | Theorems.hex_c5.hex_10.Thm_GlobalTheory_CuspNF_KprOpen_isOpen_Kpr
-- name    : GlobalTheory.CuspNF.KprOpen.isOpen_Kpr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:21:01.325398+00:00
-- url     : https://prove2.me/theorems/c510eb28-45b5-58c7-93b0-65c5b8175506
-- title:
--   Kpr Open: is Open Kpr
-- statement:
--   The Kpr Open construction uses the is Open Kpr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsOpenOhat.lean#L42-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsOpenOhat.lean#L42-L72

import Mathlib
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DifferentiableAtChart
import Definitions.hex_9b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsOpenOhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspNF Matrix Topology
open GlobalTheory GlobalTheory.CuspNF GlobalTheory.CuspNF.KprOpen

theorem GlobalTheory.CuspNF.KprOpen.isOpen_Kpr : ∀ (E : Type) [Field E] [NumberField E] (a M : ℕ), 0 < M →
    IsOpen (GlobalTheory.CuspNF.Kpr E a M : Set (GL (Fin a) (GlobalTheory.CuspRep.Af E))) := by sorry
