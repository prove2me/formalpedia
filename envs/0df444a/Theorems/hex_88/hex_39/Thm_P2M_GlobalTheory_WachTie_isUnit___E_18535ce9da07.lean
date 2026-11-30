-- Prove2me | Theorems.hex_88.hex_39.Thm_P2M_GlobalTheory_WachTie_isUnit___E_18535ce9da07
-- name    : P2M_GlobalTheory_WachTie_isUnit___E_18535ce9da07
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:40:41.464839+00:00
-- url     : https://prove2.me/theorems/88397425-b766-4553-8da0-85590f57cfb5
-- title:
--   P2 M Global Theory Wach Tie is Unit   E 18535ce9da07: P2 M Global Theory Wach Tie is Unit   E 18535ce9da07
-- statement:
--   The P2 M Global Theory Wach Tie is Unit   E 18535ce9da07 construction uses the P2 M Global Theory Wach Tie is Unit   E 18535ce9da07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumMulVecSmul.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumMulVecSmul.lean#L26-L35

import Mathlib
import Definitions.hex_6b.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MapCSmulMulVec
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_03.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordApply
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumMulVecSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.NB GlobalTheory.CycFr GlobalTheory.WachTie
open GlobalTheory GlobalTheory.WachTie

theorem P2M_GlobalTheory_WachTie_isUnit___E_18535ce9da07 {l : ℕ} {O : Type} [CommRing O] (R : Fr l O) : IsUnit (R.ι R.E) := by sorry

alias «GlobalTheory».«WachTie».«isUnit_ι_E» := P2M_GlobalTheory_WachTie_isUnit___E_18535ce9da07
