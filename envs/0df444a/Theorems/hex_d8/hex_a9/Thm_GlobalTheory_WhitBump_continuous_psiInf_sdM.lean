-- Prove2me | Theorems.hex_d8.hex_a9.Thm_GlobalTheory_WhitBump_continuous_psiInf_sdM
-- name    : GlobalTheory.WhitBump.continuous_psiInf_sdM
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:53:35.744495+00:00
-- url     : https://prove2.me/theorems/d8a99fd9-a51a-514f-b263-63ea5cb42cb1
-- title:
--   Whit Bump: continuous psi Inf sd M
-- statement:
--   The Whit Bump construction uses the continuous psi Inf sd M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerBumpArchimedeanFactorContDiffOnInvertib.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerBumpArchimedeanFactorContDiffOnInvertib.lean#L31-L36

import Mathlib
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
import Definitions.hex_d5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerBumpArchimedeanFactorContDiffOnInvertib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump Metric Set
open scoped ContDiff
open GlobalTheory GlobalTheory.WhitBump
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsTotallyComplex E]

theorem GlobalTheory.WhitBump.continuous_psiInf_sdM : Continuous fun t : Vp E n => psiInf (-sdM (nu t)) := by sorry
