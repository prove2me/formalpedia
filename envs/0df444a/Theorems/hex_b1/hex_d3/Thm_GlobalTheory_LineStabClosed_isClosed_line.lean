-- Prove2me | Theorems.hex_b1.hex_d3.Thm_GlobalTheory_LineStabClosed_isClosed_line
-- name    : GlobalTheory.LineStabClosed.isClosed_line
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:12:40.310662+00:00
-- url     : https://prove2.me/theorems/b1d3bff3-8bb1-5247-8e5e-039766b76dee
-- title:
--   Line Stab Closed: is Closed line
-- statement:
--   The Line Stab Closed construction uses the is Closed line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineStabilizerClosed.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineStabilizerClosed.lean#L31-L36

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

theorem GlobalTheory.LineStabClosed.isClosed_line [TopologicalSpace (AE F E)] [ContinuousMul (AE F E)] [T2Space (AE F E)] {n : ℕ} (x : Fin n → E) {i : Fin n} (hi : x i ≠ 0) :
    IsClosed {v : Fin n → AE F E | ∃ a : AE F E, v = a • incV F x} := by sorry
