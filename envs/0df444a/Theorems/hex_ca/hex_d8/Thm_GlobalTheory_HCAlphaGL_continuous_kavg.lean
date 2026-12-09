-- Prove2me | Theorems.hex_ca.hex_d8.Thm_GlobalTheory_HCAlphaGL_continuous_kavg
-- name    : GlobalTheory.HCAlphaGL.continuous_kavg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:44:50.313419+00:00
-- url     : https://prove2.me/theorems/cad8837e-1113-5c2f-87ef-dd2138385b28
-- title:
--   HCAlpha GL: continuous kavg
-- statement:
--   The HCAlpha GL construction uses the continuous kavg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraExistsReproducingTestFunctionGL.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraExistsReproducingTestFunctionGL.lean#L28-L38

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

theorem GlobalTheory.HCAlphaGL.continuous_kavg [FirstCountableTopology (GL (Fin a) (Cinf E))] [LocallyCompactSpace (GL (Fin a) (Cinf E))]
    [MeasurableSpace (Kinf E a)] [BorelSpace (Kinf E a)] [CompactSpace (Kinf E a)]
    (ν : Measure (Kinf E a)) [IsFiniteMeasure ν] {F : GL (Fin a) (Cinf E) → ℂ} (hF : Continuous F) :
    Continuous (kavg ν F) := by sorry
