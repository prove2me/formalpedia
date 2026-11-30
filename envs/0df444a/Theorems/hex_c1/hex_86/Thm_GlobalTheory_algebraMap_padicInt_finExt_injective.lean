-- Prove2me | Theorems.hex_c1.hex_86.Thm_GlobalTheory_algebraMap_padicInt_finExt_injective
-- name    : GlobalTheory.algebraMap_padicInt_finExt_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T02:53:23.955629+00:00
-- url     : https://prove2.me/theorems/c1866689-925d-4fb7-b344-317f9a535fc2
-- title:
--   Global Theory: algebra Map padic Int fin Ext injective
-- statement:
--   The Global Theory construction uses the algebra Map padic Int fin Ext injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraMapPadicIntFinExtInjective.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraMapPadicIntFinExtInjective.lean#L15-L18

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapPadicIntFinExtInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open GlobalTheory

theorem GlobalTheory.algebraMap_padicInt_finExt_injective {l : ℕ} [Fact l.Prime] (LL : FinExt l) :
    Function.Injective (algebraMap ℤ_[l] ↥LL.1) := by sorry
