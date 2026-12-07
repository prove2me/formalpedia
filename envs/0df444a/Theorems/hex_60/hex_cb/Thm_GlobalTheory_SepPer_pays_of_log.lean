-- Prove2me | Theorems.hex_60.hex_cb.Thm_GlobalTheory_SepPer_pays_of_log
-- name    : GlobalTheory.SepPer.pays_of_log
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:07:24.502917+00:00
-- url     : https://prove2.me/theorems/60cb8793-dee4-54aa-9298-79a7b670ba1f
-- title:
--   Sep Per: pays of log
-- statement:
--   The Sep Per construction uses the pays of log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDepthPaysEveryLoss.lean#L112-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDepthPaysEveryLoss.lean#L112-L142

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Definitions.hex_5b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridDepthPaysEveryLoss
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SepPer

theorem GlobalTheory.SepPer.pays_of_log {Q Y n N : ℝ} {fN mN : ℕ} (hQ : 0 ≤ Q) (hY : 1 ≤ Y) (hn : 0 ≤ n) (hm : mN ≠ 0) (hN : 0 < N)
    (hmain : Real.log 2 + (Q + (6 * n + 9) * fN) + fN * (Real.log 2 + mN * (Real.log 2 + Q + Real.log Y)) ≤
      Real.log N / 2) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 2 ∧ Real.exp Q * (Y * (2 * s) ^ ((1 : ℝ) / mN)) ≤ 1 / 2 ∧
      2 * Real.exp (Q + (6 * n + 9) * fN) ≤ s ^ fN * Real.sqrt N ∧ 1 < s ^ fN * Real.sqrt N := by sorry
