-- Prove2me | Theorems.hex_cb.hex_5c.Thm_GlobalTheory_DelParam_val_of_pow_associated
-- name    : GlobalTheory.DelParam.val_of_pow_associated
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:58:29.649753+00:00
-- url     : https://prove2.me/theorems/cb5c66bb-a836-5a16-89a0-3d8d2bcbac74
-- title:
--   Del Param: val of pow associated
-- statement:
--   The Del Param construction uses the val of pow associated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValOfPowAssociated.lean#L198-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValOfPowAssociated.lean#L198-L221

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeAndInvariantsGen
import Definitions.hex_1c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValOfPowAssociated
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.CycFr GlobalTheory.WachTie GlobalTheory.TorsionCard
open GlobalTheory GlobalTheory.DelParam
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.DelParam.val_of_pow_associated (P : LocPrime l) (LL : FinExt l) (x : ↥(OL LL)) (e : ℕ)
    (h : Associated (x ^ e) (l : ↥(OL LL))) :
    P.v LL (algebraMap ↥(OL LL) ↥LL.1 x) = ((1 / (e : ℚ) : ℚ) : WithTop ℚ) := by sorry
