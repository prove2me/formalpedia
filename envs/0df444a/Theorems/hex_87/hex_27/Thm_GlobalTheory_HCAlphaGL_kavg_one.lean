-- Prove2me | Theorems.hex_87.hex_27.Thm_GlobalTheory_HCAlphaGL_kavg_one
-- name    : GlobalTheory.HCAlphaGL.kavg_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:45:19.757363+00:00
-- url     : https://prove2.me/theorems/87270cc2-97a4-5a4c-9de7-dd3eaa7444db
-- title:
--   HCAlpha GL: kavg one
-- statement:
--   The HCAlpha GL construction uses the kavg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraExistsReproducingTestFunctionGL.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraExistsReproducingTestFunctionGL.lean#L40-L42

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_de.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZeroMemSphSpace
import Definitions.hex_01.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarishChandraReproducingFunctionGLinfinityStatement
import Definitions.hex_87.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraExistsReproducingTestFunctionGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.HCAlphaGL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.HCAlphaGL.kavg_one [MeasurableSpace (Kinf E a)] (ν : Measure (Kinf E a)) [IsProbabilityMeasure ν]
    (F : GL (Fin a) (Cinf E) → ℂ) : kavg ν F 1 = F 1 := by sorry
