-- Prove2me | Theorems.hex_cd.hex_c6.Thm_GlobalTheory_SUCong_levSurj_detcT
-- name    : GlobalTheory.SUCong.levSurj_detcT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:38:43.987308+00:00
-- url     : https://prove2.me/theorems/cdc63554-8ee5-5f4c-aa74-b33784202f94
-- title:
--   SUCong: lev Surj detc T
-- statement:
--   The SUCong construction uses the lev Surj detc T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapSurjectiveSkew.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapSurjectiveSkew.lean#L65-L67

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

theorem GlobalTheory.SUCong.levSurj_detcT {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
    (τ : R →+* R) (M : Matrix n n R) : (Formalism.UG.cT τ M).det = τ M.det := by sorry
