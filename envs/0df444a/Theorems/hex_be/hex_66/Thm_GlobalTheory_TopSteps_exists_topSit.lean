-- Prove2me | Theorems.hex_be.hex_66.Thm_GlobalTheory_TopSteps_exists_topSit
-- name    : GlobalTheory.TopSteps.exists_topSit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:20:27.027234+00:00
-- url     : https://prove2.me/theorems/be66f74a-a105-58bf-b832-0913ef7b65b5
-- title:
--   Top Steps: exists top Sit
-- statement:
--   The Top Steps construction uses the exists top Sit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsResCharP.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsResCharP.lean#L9-L13

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_87.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCycOInvPow
import Definitions.hex_d2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsResCharP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps
open GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.PhiGam Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem GlobalTheory.TopSteps.exists_topSit {l : ℕ} [Fact l.Prime] (hl : 17 ≤ l) (P : LocPrime l) (AI : LocAinf l P)
    (hT : Nonempty (LocTied l P AI)) : ∃ S : TopSit P, S.r = 1 ∧ S.n = 1 ∧ S.D.t = 2 := by sorry
