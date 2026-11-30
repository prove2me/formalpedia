-- Prove2me | Theorems.hex_4e.hex_4d.Thm_GlobalTheory_PsChar_mem_traceKer
-- name    : GlobalTheory.PsChar.mem_traceKer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:52:07.01598+00:00
-- url     : https://prove2.me/theorems/4e4d0932-eec2-4cb1-a4a6-5dd88470618f
-- title:
--   Ps Char: mem trace Ker
-- statement:
--   The Ps Char construction uses the mem trace Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteSemisimple.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteSemisimple.lean#L50-L52

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_99.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLinearExtension
import Definitions.hex_5b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CayleyHamilton
import Definitions.hex_de.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PseudoCharacterApplyIdempotentNatLeStatement
import Definitions.hex_51.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PseudoCharacterEqZeroOfIsNilpotentStatement
import Definitions.hex_44.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteAndIsSemisimpleRingOfNoNilIdealsBoundedIdeStatement
import Definitions.hex_ea.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemisimpleRepOfIsSemisimpleRingRangeStatement
import Definitions.hex_81.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralLinearFormPiMatrixEqSumTraceStatement
import Definitions.hex_57.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgHomTraceEqSumMultTraceStatement
import Definitions.hex_2c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSemisimple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.PsChar
open GlobalTheory GlobalTheory.PsChar

theorem GlobalTheory.PsChar.mem_traceKer {k A : Type} [Field k] [Ring A] [Algebra k A] (T : A →ₗ[k] k)
    (hc : ∀ x y, T (x * y) = T (y * x)) (x : A) : x ∈ traceKer T hc ↔ ∀ y, T (x * y) = 0 := by sorry
