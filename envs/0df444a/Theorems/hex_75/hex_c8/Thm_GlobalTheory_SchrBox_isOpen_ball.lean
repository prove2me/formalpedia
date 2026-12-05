-- Prove2me | Theorems.hex_75.hex_c8.Thm_GlobalTheory_SchrBox_isOpen_ball
-- name    : GlobalTheory.SchrBox.isOpen_ball
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:49:46.490191+00:00
-- url     : https://prove2.me/theorems/75c8059d-c3cd-5b8d-aff3-6a31f706ee46
-- title:
--   Schr Box: is Open ball
-- statement:
--   The Schr Box construction uses the is Open ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatSpanBoxIndicatorSchrodinger.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatSpanBoxIndicatorSchrodinger.lean#L67-L77

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_12.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSpanBoxIndicatorSchrodinger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped GlobalTheory.VacAny
open Filter Topology
open GlobalTheory GlobalTheory.SchrBox
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

theorem GlobalTheory.SchrBox.isOpen_ball (n : ℤ) : IsOpen {y : Fv F v | Valued.v y ≤ WithZero.exp n} := by sorry
