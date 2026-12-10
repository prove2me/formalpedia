-- Prove2me | Theorems.hex_a7.hex_83.Thm_GlobalTheory_Mem_Top_Bl_lg_vals_roots
-- name    : GlobalTheory.Mem.Top.Bl.lg_vals_roots
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T13:20:20.371146+00:00
-- url     : https://prove2.me/theorems/a783afc3-60aa-527e-9f59-b5137c16380a
-- title:
--   Bl: lg vals roots
-- statement:
--   The Bl construction uses the lg vals roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepColWPinned.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepColWPinned.lean#L14-L26

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_7e.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotConditionOfFalse
import Definitions.hex_7e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetsInOfIsTw
import Definitions.hex_30.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHalfSelectionSplitPlacesBase
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnInputAssembled
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepColWPinned
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain

theorem GlobalTheory.Mem.Top.Bl.lg_vals_roots (K : Ctx) : large₂ K fun B f T =>
    (∀ ξ ∈ T.set f, ∀ P, ∃ z : B.LL, B.embLL z = ((ξ.val P : ℂˣ) : ℂ)) ∧
    ∀ ξ ∈ T.set f, ∀ P, ¬ ξ.UnrAt P → ∃ ζ : B.LL, IsPrimitiveRoot ζ (Ideal.absNorm P.asIdeal) := by sorry
