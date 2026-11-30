-- Prove2me | Theorems.hex_9c.hex_0c.Thm_Formalism_MainNotions_InvariantsGenerators_InvariantsFromGenerators_oneInj_sit
-- name    : Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.oneInj_sit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:06:24.630166+00:00
-- url     : https://prove2.me/theorems/9c0ca759-a8d2-54e3-b2ff-dd4c17e0e3b1
-- title:
--   Invariants From Generators: one Inj sit
-- statement:
--   The Invariants From Generators construction uses the one Inj sit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ZlWCbInjective.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ZlWCbInjective.lean#L45-L47

import Mathlib
import Definitions.hex_af.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsIsoOfGenerators
import Definitions.hex_c5.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_ZlWCbInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation TensorProduct
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.oneInj_sit (LT : LocTheory) (HW : HWOf LT) (AI : LocAinf l (LT l)) (K : FinExt l) (s : ℕ)
    (LL : FinExt l) (h : Good K s LL) : OneInj (sit LT HW l AI K s LL h) := by sorry
