-- Prove2me | Theorems.hex_d3.hex_3f.Thm_GlobalTheory_WeilSchrodinger_DblTargetF_isHeckeCharF_one
-- name    : GlobalTheory.WeilSchrodinger.DblTargetF.isHeckeCharF_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T23:10:45.498889+00:00
-- url     : https://prove2.me/theorems/d33f3987-5bd1-5f1c-8fdc-3c57e8afe023
-- title:
--   Dbl Target F: is Hecke Char F one
-- statement:
--   The Dbl Target F construction uses the is Hecke Char F one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReindexDblIncM.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReindexDblIncM.lean#L65-L66

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.WeilSchrodinger GlobalTheory.WeilSchrodinger.DblTargetF
open GlobalTheory.WeilSchrodinger.DblTarget
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.WeilSchrodinger.DblTargetF.isHeckeCharF_one : Formalism.IndefR.DatumF.IsHeckeCharF (1 : (AF F ⊗[F] E)ˣ →* Circle) := by sorry
