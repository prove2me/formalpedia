-- Prove2me | Theorems.hex_4e.hex_cd.Thm_GlobalTheory_ParamExists_self_mem
-- name    : GlobalTheory.ParamExists.self_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:20:32.600501+00:00
-- url     : https://prove2.me/theorems/4ecd8ae4-a46a-5959-838b-1538ef0cf1a5
-- title:
--   Param Exists: self mem
-- statement:
--   The Param Exists construction uses the self mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquarefreeMonicPolyLabelsSemisimpleParameter.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquarefreeMonicPolyLabelsSemisimpleParameter.lean#L58-L59

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_a2.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquarefreeMonicPolyLabelsSemisimpleParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel
open GlobalTheory GlobalTheory.ParamExists
open GlobalTheory.GoodCharsCompare
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.ParamExists.self_mem (y : Fbar p) : y ∈ Formalism.CyclotomicNorms.rootsBar (minpoly (ZMod p) y) := by sorry
