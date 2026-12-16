-- Prove2me | Theorems.hex_a6.hex_57.Thm_GlobalTheory_FrameB_odd_YtMat
-- name    : GlobalTheory.FrameB.odd_YtMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:45:11.498257+00:00
-- url     : https://prove2.me/theorems/a65728da-11d5-513c-a1b4-d19f742c1a09
-- title:
--   Frame B: odd Yt Mat
-- statement:
--   The Frame B construction uses the odd Yt Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EquivFrameBTheta.lean#L102-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EquivFrameBTheta.lean#L102-L126

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Finset
noncomputable section
open GlobalTheory GlobalTheory.FrameB
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (j : ℕ)
variable (U W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc)

theorem GlobalTheory.FrameB.odd_YtMat (v : X.Pl) (s : Fin (X.G.P.n' v)) (κ : Kc) (h : (U v s).transpose = κ • (W v s).adjugate) :
    (YtMat X Kc j v s).map (thU X Kc j U) = cD X Kc j κ • (YtMat X Kc j v s).map (mapT X Kc j W) := by sorry
