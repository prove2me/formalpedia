-- Prove2me | Theorems.hex_6b.hex_ba.Thm_GlobalTheory_InertTypeIso_iso_filter_pos
-- name    : GlobalTheory.InertTypeIso.iso_filter_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:04:13.765047+00:00
-- url     : https://prove2.me/theorems/6bba93fa-eea2-57d6-ab01-1b702f41a6ec
-- title:
--   Inert Type Iso: iso filter pos
-- statement:
--   The Inert Type Iso construction uses the iso filter pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InTypeIsoSortedPos.lean#L59-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InTypeIsoSortedPos.lean#L59-L74

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef
noncomputable section
open GlobalTheory GlobalTheory.InertTypeIso
open Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : Ideal (𝓞 E))

theorem GlobalTheory.InertTypeIso.iso_filter_pos (s : List ℕ) :
    Nonempty (inType P s ≃ₗ[𝓞 E] inType P (s.filter (fun a => 0 < a))) := by sorry
