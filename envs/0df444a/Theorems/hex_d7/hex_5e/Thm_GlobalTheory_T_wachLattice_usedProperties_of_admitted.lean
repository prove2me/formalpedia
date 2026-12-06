-- Prove2me | Theorems.hex_d7.hex_5e.Thm_GlobalTheory_T_wachLattice_usedProperties_of_admitted
-- name    : GlobalTheory.T.wachLattice_usedProperties_of_admitted
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:00:00.566485+00:00
-- url     : https://prove2.me/theorems/d75e96ab-bc93-568f-b60b-86e1c68ce8fa
-- title:
--   T: wach Lattice used Properties of admitted
-- statement:
--   The T construction uses the wach Lattice used Properties of admitted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeUsedPropertiesOfAdmittedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeUsedPropertiesOfAdmittedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_49.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeUsedPropertiesOfAdmitted
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_06.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeUsedPropertiesOfAdmittedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.wachLattice_usedProperties_of_admitted : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), tableLineDegreeTwo.admitted D HW F Cm → ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hA : CaseA K LL), GlobalTheory.WachUse.QN ((HW l).W K 1 LL hA.2.2) := by sorry
