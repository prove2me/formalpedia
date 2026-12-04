-- Prove2me | Theorems.hex_b8.hex_0c.Thm_GlobalTheory_InertValRestr_liesOver_of_isInertAt
-- name    : GlobalTheory.InertValRestr.liesOver_of_isInertAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:22:32.197034+00:00
-- url     : https://prove2.me/theorems/b80c938c-de56-599d-ac48-c37db52b160d
-- title:
--   Inert Val Restr: lies Over of is Inert At
-- statement:
--   The Inert Val Restr construction uses the lies Over of is Inert At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationAlgebraMapEqOfInertPlace.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationAlgebraMapEqOfInertPlace.lean#L9-L18

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_c5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgebraMapEqOfInertPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
open GlobalTheory GlobalTheory.InertValRestr

theorem GlobalTheory.InertValRestr.liesOver_of_isInertAt {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    (hin : Formalism.UG.IsInertAt F E v w) : w.asIdeal.LiesOver v.asIdeal := by sorry
