-- Prove2me | Theorems.hex_92.hex_f9.Thm_GlobalTheory_IntTerm_RecTerm_isId_props
-- name    : GlobalTheory.IntTerm.RecTerm.isId_props
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:13:33.994539+00:00
-- url     : https://prove2.me/theorems/92f9eeeb-0858-58b9-96c9-68b543fa73be
-- title:
--   Rec Term: is Id props
-- statement:
--   The Rec Term construction uses the is Id props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L530-L537
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L530-L537

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u u' : D.what₂.Word}

theorem GlobalTheory.IntTerm.RecTerm.isId_props (t : RecTerm D u u') :
    (t.isId ↔ t.FeqF) ∧ (t.inS ↔ t.FeqF) ∧ (t.isId → t.relevant ∧ t.GF D.host.F = 0) := by sorry
