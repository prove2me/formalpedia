-- Prove2me | Theorems.hex_bd.hex_bd.Thm_GlobalTheory_T_conjugate_place_lies_over
-- name    : GlobalTheory.T.conjugate_place_lies_over
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:32:10.622821+00:00
-- url     : https://prove2.me/theorems/bdbd4907-4f6a-5e8f-8779-9049871fdec4
-- title:
--   T: conjugate place lies over
-- statement:
--   The T construction uses the conjugate place lies over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugatePlaceLiesOver.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugatePlaceLiesOver.lean#L8-L9

import Mathlib
import Definitions.hex_2e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilMeasureOfCongruentForm
import Mathlib
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
import Definitions.hex_53.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePlaceLiesOver
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.StabFin
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conjugate_place_lies_over : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (ψ : G.F →+* PadicAlgCl p), ¬ LiesOver G.Kq G.u ψ → LiesOver G.Kq G.u (ψ.comp (IsCMField.complexConj G.F : G.F →+* G.F)) := by sorry
