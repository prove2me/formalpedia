-- Prove2me | Theorems.hex_ad.hex_96.Thm_Auto_twistedAverageAtScale_memLp
-- name    : Auto.twistedAverageAtScale_memLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:22:34.89055+00:00
-- url     : https://prove2.me/theorems/ad9626d0-b054-5e41-9b04-de83e583dcb8
-- title:
--   Auto: twisted Average At Scale mem Lp
-- statement:
--   The Auto construction uses the twisted Average At Scale mem Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2233-L2240
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2233-L2240

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.twistedAverageAtScale_memLp {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (rteRealVector n) ℝ) {t : ℝ} (ht : 0 < t) :
    MemLp (fun x ↦ Auto.rteTwistedAverageAtScale t unitIntervalKernel
      (fun i y ↦ f i y) x) 2 volume := by sorry
