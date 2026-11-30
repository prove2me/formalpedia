-- Prove2me | Theorems.hex_60.hex_47.Thm_P2M_GlobalTheory_TorsionForm_OneVec_CurvPull_wedge_neg__936038e5d82a
-- name    : P2M_GlobalTheory_TorsionForm_OneVec_CurvPull_wedge_neg__936038e5d82a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:24:56.834412+00:00
-- url     : https://prove2.me/theorems/60472725-a3a9-5580-bbc9-33d382d2d450
-- title:
--   P2 M Global Theory Torsion Form One Vec Curv Pull wedge neg  936038e5d82a: P2 M Global Theory Torsion Form One Vec Curv Pull wedge neg  936038e5d82a
-- statement:
--   The P2 M Global Theory Torsion Form One Vec Curv Pull wedge neg  936038e5d82a construction uses the P2 M Global Theory Torsion Form One Vec Curv Pull wedge neg  936038e5d82a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePullbackOneVector.lean#L116-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePullbackOneVector.lean#L116-L117

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.CurvPull
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem P2M_GlobalTheory_TorsionForm_OneVec_CurvPull_wedge_neg__936038e5d82a {m : ℕ} (i : Fin m) (w : Ext m) : wedge i (-w) = -wedge i w := by sorry

alias «GlobalTheory».«TorsionForm».«OneVec».«CurvPull».«wedge_neg'» := P2M_GlobalTheory_TorsionForm_OneVec_CurvPull_wedge_neg__936038e5d82a
