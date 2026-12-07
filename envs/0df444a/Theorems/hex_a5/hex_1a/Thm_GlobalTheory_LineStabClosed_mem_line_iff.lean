-- Prove2me | Theorems.hex_a5.hex_1a.Thm_GlobalTheory_LineStabClosed_mem_line_iff
-- name    : GlobalTheory.LineStabClosed.mem_line_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:12:30.652106+00:00
-- url     : https://prove2.me/theorems/a51a98b5-38ea-5be6-9070-5b8c01d8f365
-- title:
--   Line Stab Closed: mem line iff
-- statement:
--   The Line Stab Closed construction uses the mem line iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineStabilizerClosed.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineStabilizerClosed.lean#L16-L29

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_7e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LineStabClosed
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LineStabClosed.mem_line_iff {n : ℕ} (x : Fin n → E) {i : Fin n} (hi : x i ≠ 0) (v : Fin n → AE F E) :
    (∃ a : AE F E, v = a • incV F x) ↔ ∀ r, v r * incV F x i = v i * incV F x r := by sorry
