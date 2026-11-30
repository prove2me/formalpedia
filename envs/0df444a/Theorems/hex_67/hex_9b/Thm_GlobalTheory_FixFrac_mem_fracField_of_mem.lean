-- Prove2me | Theorems.hex_67.hex_9b.Thm_GlobalTheory_FixFrac_mem_fracField_of_mem
-- name    : GlobalTheory.FixFrac.mem_fracField_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:23:09.993793+00:00
-- url     : https://prove2.me/theorems/679b4662-0ac4-46a4-b75f-9d5726cdb474
-- title:
--   Fix Frac: mem frac Field of mem
-- statement:
--   The Fix Frac construction uses the mem frac Field of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerGaloisFixedEqDivLevelElements.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerGaloisFixedEqDivLevelElements.lean#L39-L41

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f5.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerGaloisFixedEqDivLevelElements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog
noncomputable section
open GlobalTheory GlobalTheory.FixFrac
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.FixFrac.mem_fracField_of_mem (T : Tower p Ω) {m : ℕ} {a : Ω} (ha : a ∈ Lev T m) :
    a ∈ fracField T := by sorry
