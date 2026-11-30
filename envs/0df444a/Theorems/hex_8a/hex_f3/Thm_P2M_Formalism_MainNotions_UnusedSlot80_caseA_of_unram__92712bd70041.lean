-- Prove2me | Theorems.hex_8a.hex_f3.Thm_P2M_Formalism_MainNotions_UnusedSlot80_caseA_of_unram__92712bd70041
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_caseA_of_unram__92712bd70041
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:43:43.219427+00:00
-- url     : https://prove2.me/theorems/8af3242e-3c22-5caa-9acd-ac358d698f59
-- title:
--   P2 M Formalism Main Notions Unused Slot80 case A of unram  92712bd70041: P2 M Formalism Main Notions Unused Slot80 case A of unram  92712bd70041
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 case A of unram  92712bd70041 construction uses the P2 M Formalism Main Notions Unused Slot80 case A of unram  92712bd70041 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/WachFrobeniusLatticeUnramifiedFunctor.lean#L534-L538
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/WachFrobeniusLatticeUnramifiedFunctor.lean#L534-L538

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
open WachFrobeniusLattice

theorem P2M_Formalism_MainNotions_UnusedSlot80_caseA_of_unram__92712bd70041 {l : ℕ} [Fact l.Prime] (P : LocPrime l) (H : LocHW l P) {K LL : FinExt l}
    (h : Good K 1 LL) (hK : K.1 ≤ MaximalUnramifiedExtension l) (hl : l ≠ 2) : Formalism.MainNotions.LiftingTheory.CaseA (H.W K 1 LL h) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«caseA_of_unram'» := P2M_Formalism_MainNotions_UnusedSlot80_caseA_of_unram__92712bd70041
