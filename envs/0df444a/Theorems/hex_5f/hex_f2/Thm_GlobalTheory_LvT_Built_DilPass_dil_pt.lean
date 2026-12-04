-- Prove2me | Theorems.hex_5f.hex_f2.Thm_GlobalTheory_LvT_Built_DilPass_dil_pt
-- name    : GlobalTheory.LvT.Built.DilPass.dil_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:51:22.352374+00:00
-- url     : https://prove2.me/theorems/5ff206fa-0d26-595a-9e65-76cf8610f9f0
-- title:
--   Dil Pass: dil pt
-- statement:
--   The Dil Pass construction uses the dil pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DilateLawPointKernelOfCoefficientKernel.lean#L59-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DilateLawPointKernelOfCoefficientKernel.lean#L59-L81

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DilateLawPointKernelOfCoefficientKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.DilPass
variable {D : D7} {u : D.what₂.Word}

theorem GlobalTheory.LvT.Built.DilPass.dil_pt {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i} (R : B.Real i sp M)
    (v : B.ch.A.vT) (a : (B.ch.A.Fv v)ˣ) (b : (B.I.S i).β) (d : (B.I.S i).D b) :
    M.Dil v a (R.pt b d) (R.pt b ((B.J.A i).dia b (B.pr v) a d)) := by sorry
