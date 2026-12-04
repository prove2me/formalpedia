-- Prove2me | Theorems.hex_87.hex_0b.Thm_GlobalTheory_BoxDecomp_B_mem_nhds
-- name    : GlobalTheory.BoxDecomp.B_mem_nhds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:00:01.866717+00:00
-- url     : https://prove2.me/theorems/870bc4c5-d949-586b-9b00-6d21966f0411
-- title:
--   Box Decomp: B mem nhds
-- statement:
--   The Box Decomp construction uses the B mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatMemSpanCoordinateBoxIndicators.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatMemSpanCoordinateBoxIndicators.lean#L64-L68

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_de.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatMemSpanCoordinateBoxIndicators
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
noncomputable section
open GlobalTheory GlobalTheory.BoxDecomp
open Topology Filter
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

theorem GlobalTheory.BoxDecomp.B_mem_nhds (κ : Type) [Fintype κ] (N : ℕ) : B v κ N ∈ 𝓝 (0 : κ → Fv F v) := by sorry
