-- Prove2me | Theorems.hex_4a.hex_22.Thm_P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_orth__4528501dc737
-- name    : P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_orth__4528501dc737
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:51:10.780361+00:00
-- url     : https://prove2.me/theorems/4a228dd0-3bc8-465a-8bb2-71eb22a94e8c
-- title:
--   P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem orth  4528501dc737: P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem orth  4528501dc737
-- statement:
--   The P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem orth  4528501dc737 construction uses the P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem orth  4528501dc737 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L15-L17

import Mathlib
import Definitions.hex_e4.hex_3d.Def_Formalism_PeriodIntegrals_ScalRelRepFree
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalRelRepFree
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_orth__4528501dc737 {U : Submodule E S.V} {v : S.V} : v ∈ orth S U ↔ ∀ x ∈ U, S.hT x v = 0 := by sorry

alias «PI».«UnitaryGroupMassFormula».«ScalRelRepFree».«mem_orth'» := P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_orth__4528501dc737
