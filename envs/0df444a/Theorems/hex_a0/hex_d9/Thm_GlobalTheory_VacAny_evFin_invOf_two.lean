-- Prove2me | Theorems.hex_a0.hex_d9.Thm_GlobalTheory_VacAny_evFin_invOf_two
-- name    : GlobalTheory.VacAny.evFin_invOf_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:57:34.198368+00:00
-- url     : https://prove2.me/theorems/a0d9a36d-d98f-5f5a-b1b8-28e3a1a1c0df
-- title:
--   Vac Any: ev Fin inv Of two
-- statement:
--   The Vac Any construction uses the ev Fin inv Of two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAtPlace.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAtPlace.lean#L43-L46

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.VacAny
variable {F : Type} [Field F] [NumberField F]
variable {v : HeightOneSpectrum (𝓞 F)}
local notation "ev" => GlobalTheory.AdelicU.evFin F v

theorem GlobalTheory.VacAny.evFin_invOf_two : ev (⅟(2 : AF F)) = ⅟(2 : Fv F v) := by sorry
