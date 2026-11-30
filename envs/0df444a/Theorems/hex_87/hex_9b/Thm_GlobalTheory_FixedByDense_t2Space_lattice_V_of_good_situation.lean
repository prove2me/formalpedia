-- Prove2me | Theorems.hex_87.hex_9b.Thm_GlobalTheory_FixedByDense_t2Space_lattice_V_of_good_situation
-- name    : GlobalTheory.FixedByDense.t2Space_lattice_V_of_good_situation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:19:14.090236+00:00
-- url     : https://prove2.me/theorems/879b26e5-2c44-5e9d-bed7-6b61eabcda63
-- title:
--   Fixed By Dense: t2 Space lattice V of good situation
-- statement:
--   The Fixed By Dense construction uses the t2 Space lattice V of good situation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantsStatementHolds.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantsStatementHolds.lean#L70-L73

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_af.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsIsoOfGenerators
import Definitions.hex_c5.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_ZlWCbInjective
import Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
import Definitions.hex_5d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FixedByDense
open Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation TensorProduct
variable {l : ℕ} [Fact l.Prime]
attribute [local instance] GlobalTheory.FixedByDense.contMulLL
attribute [local instance] GlobalTheory.FixedByDense.contAddLL

theorem GlobalTheory.FixedByDense.t2Space_lattice_V_of_good_situation (LT : LocTheory) (HW : HWOf LT) (AI : LocAinf l (LT l)) (K : FinExt l) (s : ℕ)
    (LL : FinExt l) (h : Good K s LL) (T : LocLat (sit LT HW l AI K s LL h).G (sit LT HW l AI K s LL h).Qp
      (sit LT HW l AI K s LL h).LL (sit LT HW l AI K s LL h).O) : T2Space T.V := by sorry
