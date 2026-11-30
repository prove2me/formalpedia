-- Prove2me | Theorems.hex_9a.hex_b3.Thm_GlobalTheory_FixedByDense_dense_PGen
-- name    : GlobalTheory.FixedByDense.dense_PGen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:20:00.709466+00:00
-- url     : https://prove2.me/theorems/9ab363bc-b08e-5899-b090-1dc3dd7194fb
-- title:
--   Fixed By Dense: dense PGen
-- statement:
--   The Fixed By Dense construction uses the dense PGen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantsStatementHolds.lean#L222-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantsStatementHolds.lean#L222-L325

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation Topology Filter
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.FixedByDense.dense_PGen (LT : LocTheory) (HW : HWOf LT) (AI : LocAinf l (LT l)) (K LL : FinExt l)
    (hl2 : l ≠ 2) (h : Good K 1 LL) : Dense (PGen (sit LT HW l AI K 1 LL h)) := by sorry
