-- Prove2me | Theorems.hex_c8.hex_3c.Thm_GlobalTheory_SWACase_all_iff_ranges
-- name    : GlobalTheory.SWACase.all_iff_ranges
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:23.046012+00:00
-- url     : https://prove2.me/theorems/c83cab84-478b-5c09-b139-2d58eaeaa518
-- title:
--   SWACase: all iff ranges
-- statement:
--   The SWACase construction uses the all iff ranges property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/WeilRangeOfAll.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/WeilRangeOfAll.lean#L98-L99

import Mathlib
import Definitions.hex_22.hex_db.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicWitt_981ed1485b636a38
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WeilRangeOfAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory GlobalTheory.SWACase
open GlobalTheory.SWLit

theorem GlobalTheory.SWACase.all_iff_ranges : GlobalTheory.Published.SiegelWeilAnisotropicWitt ↔ WeilRange ∧ MidRange ∧ LowRange := by sorry
