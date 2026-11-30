-- Prove2me | Theorems.hex_62.hex_4d.Thm_GlobalTheory_SUCong_levSurj_detCong
-- name    : GlobalTheory.SUCong.levSurj_detCong
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:38:45.11877+00:00
-- url     : https://prove2.me/theorems/624d4b71-875b-5a41-aef6-4f23a8a46f22
-- title:
--   SUCong: lev Surj det Cong
-- statement:
--   The SUCong construction uses the lev Surj det Cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapSurjectiveSkew.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapSurjectiveSkew.lean#L32-L37

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_5d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceLiftLieElementStatement
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormHasUnitVectorStatement
import Definitions.hex_b0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruencePrescribedDetStatement
import Definitions.hex_f5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapSurjectiveSkew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong

theorem GlobalTheory.SUCong.levSurj_detCong : ∀ {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n R)
    (p t : R) (k : ℕ), 1 ≤ k → M.trace = p * t → ∃ s, (1 + p ^ k • M).det = 1 + p ^ (k + 1) * s := by sorry
