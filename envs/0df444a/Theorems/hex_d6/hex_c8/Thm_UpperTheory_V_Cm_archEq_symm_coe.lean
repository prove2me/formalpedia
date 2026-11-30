-- Prove2me | Theorems.hex_d6.hex_c8.Thm_UpperTheory_V_Cm_archEq_symm_coe
-- name    : UpperTheory.V.Cm.archEq_symm_coe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:03:48.279128+00:00
-- url     : https://prove2.me/theorems/d6c82bbf-3b53-5f0d-b041-11c4813ba5ac
-- title:
--   Cm: arch Eq symm coe
-- statement:
--   The Cm construction uses the arch Eq symm coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/GrpEqMemArchCompact.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/GrpEqMemArchCompact.lean#L20-L23

import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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

theorem UpperTheory.V.Cm.archEq_symm_coe (z : archGroup E a) :
    (archEq E a).symm ((z : (ArchMatrix E a)ˣ) : ArchMatrix E a) = toL ((grpEq E a).symm z).val := by sorry
