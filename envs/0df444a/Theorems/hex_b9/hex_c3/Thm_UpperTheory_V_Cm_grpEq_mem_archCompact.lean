-- Prove2me | Theorems.hex_b9.hex_c3.Thm_UpperTheory_V_Cm_grpEq_mem_archCompact
-- name    : UpperTheory.V.Cm.grpEq_mem_archCompact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:03:44.440207+00:00
-- url     : https://prove2.me/theorems/b9c37ca1-32f3-51a8-a756-125cf855b9bd
-- title:
--   Cm: grp Eq mem arch Compact
-- statement:
--   The Cm construction uses the grp Eq mem arch Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/GrpEqMemArchCompact.lean#L121-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/GrpEqMemArchCompact.lean#L121-L144

import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped ContDiff Topology
open UpperTheory UpperTheory.V UpperTheory.V.Cm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem UpperTheory.V.Cm.grpEq_mem_archCompact (y : GL (Fin a) (Cinf E)) :
    grpEq E a y ∈ archCompact E a ↔ y.val ∈ Matrix.unitaryGroup (Fin a) (Cinf E) := by sorry
