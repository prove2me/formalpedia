-- Prove2me | Theorems.hex_5d.hex_72.Thm_GlobalTheory_VacAny_at_neg
-- name    : GlobalTheory.VacAny.at_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:57:13.862012+00:00
-- url     : https://prove2.me/theorems/5d72f654-9928-5292-8f96-6a277f41760a
-- title:
--   Vac Any: at neg
-- statement:
--   The Vac Any construction uses the at neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAtPlace.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAtPlace.lean#L64-L65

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

theorem GlobalTheory.VacAny.at_neg {x : AF F} (hx : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At ev x) : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At ev (-x) := by sorry
