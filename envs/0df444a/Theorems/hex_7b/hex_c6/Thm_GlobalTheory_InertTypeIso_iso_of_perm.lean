-- Prove2me | Theorems.hex_7b.hex_c6.Thm_GlobalTheory_InertTypeIso_iso_of_perm
-- name    : GlobalTheory.InertTypeIso.iso_of_perm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:22:51.253175+00:00
-- url     : https://prove2.me/theorems/7bc63802-ea25-56d2-877f-666d15b35e46
-- title:
--   Inert Type Iso: iso of perm
-- statement:
--   The Inert Type Iso construction uses the iso of perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InTypeIsoSortedPos.lean#L40-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InTypeIsoSortedPos.lean#L40-L57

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

theorem GlobalTheory.InertTypeIso.iso_of_perm {s t : List ℕ} (h : s.Perm t) :
    Nonempty (inType P s ≃ₗ[𝓞 E] inType P t) := by sorry
