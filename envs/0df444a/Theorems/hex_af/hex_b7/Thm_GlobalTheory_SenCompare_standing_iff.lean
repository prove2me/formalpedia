-- Prove2me | Theorems.hex_af.hex_b7.Thm_GlobalTheory_SenCompare_standing_iff
-- name    : GlobalTheory.SenCompare.standing_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:30:16.788532+00:00
-- url     : https://prove2.me/theorems/afb7b546-ea23-5653-ac41-dda0bbb8e3b5
-- title:
--   Sen Compare: standing iff
-- statement:
--   The Sen Compare construction uses the standing iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsInvMultOfIsGenWith.lean#L145-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsInvMultOfIsGenWith.lean#L145-L148

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_a1.hex_f6.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SenWeights
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DiagonalQuotientEigen
import Definitions.hex_6d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantCoboundaries
import Definitions.hex_60.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInvMultOfIsGenWith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SenCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc TensorProduct GlobalTheory.IndefiniteRowSideFullHecke
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (H : LocHW l P)
variable {K LL : FinExt l} (hA : CaseA K LL)

theorem GlobalTheory.SenCompare.standing_iff {hg : Good K 1 LL} (lam : ↥(OL LL)) :
    Standing P K LL (H.W K 1 LL hg).emb lam ↔ 5 ≤ l ∧ CaseA K LL ∧ Irreducible lam := by sorry
