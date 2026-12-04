-- Prove2me | Theorems.hex_4d.hex_c3.Thm_GlobalTheory_DelParam_trace_ring
-- name    : GlobalTheory.DelParam.trace_ring
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:34:42.676712+00:00
-- url     : https://prove2.me/theorems/4dc34e35-cef6-5757-ac2d-5cc42deab707
-- title:
--   Del Param: trace ring
-- statement:
--   The Del Param construction uses the trace ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValOfPowAssociated.lean#L296-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValOfPowAssociated.lean#L296-L309

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeAndInvariantsGen
import Definitions.hex_1c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValOfPowAssociated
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
variable {P : LocPrime l} (H : LocHW l P) {K LL : FinExt l} (h : Good K 1 LL) (hl : l ≠ 2)
include hl
set_option maxHeartbeats 800000

theorem GlobalTheory.DelParam.trace_ring (h1 : Module.finrank ↥(K0 K) ↥K.1 = 1) :
    Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations (H.W K 1 LL h) 1 (l - 1) (H.W K 1 LL h).π₀
      (fun _ => Polynomial.X + Polynomial.C ((l : ℕ) : ↥(OL LL))) := by sorry
