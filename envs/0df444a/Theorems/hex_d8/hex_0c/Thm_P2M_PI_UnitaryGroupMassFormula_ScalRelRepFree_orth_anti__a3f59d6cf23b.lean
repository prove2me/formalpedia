-- Prove2me | Theorems.hex_d8.hex_0c.Thm_P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_orth_anti__a3f59d6cf23b
-- name    : P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_orth_anti__a3f59d6cf23b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:37:56.457234+00:00
-- url     : https://prove2.me/theorems/d80cd849-cb2b-5187-81fb-1884a84c1bf5
-- title:
--   P2 M PI Unitary Group Mass Formula Scal Rel Rep Free orth anti  a3f59d6cf23b: P2 M PI Unitary Group Mass Formula Scal Rel Rep Free orth anti  a3f59d6cf23b
-- statement:
--   The P2 M PI Unitary Group Mass Formula Scal Rel Rep Free orth anti  a3f59d6cf23b construction uses the P2 M PI Unitary Group Mass Formula Scal Rel Rep Free orth anti  a3f59d6cf23b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L19-L21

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

theorem P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_orth_anti__a3f59d6cf23b {U U' : Submodule E S.V} (h : U ≤ U') {v : S.V} (hv : v ∈ orth S U') :
    v ∈ orth S U := by sorry

alias «PI».«UnitaryGroupMassFormula».«ScalRelRepFree».«orth_anti'» := P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_orth_anti__a3f59d6cf23b
