-- Prove2me | Theorems.hex_8c.hex_b0.Thm_Auto_doubledEndpoint_evenJump
-- name    : Auto.doubledEndpoint_evenJump
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:45.714815+00:00
-- url     : https://prove2.me/theorems/8cb012a1-3a1f-582a-8696-d643495072c3
-- title:
--   Auto: doubled Endpoint even Jump
-- statement:
--   The Auto construction uses the doubled Endpoint even Jump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L547-L559
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L547-L559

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

theorem Auto.doubledEndpoint_evenJump {J k : ℕ} (N : Fin (J + 1) → ℕ)
    (e : Fin k → Fin J) (hk : 0 < k) (i : Fin k) :
    doubledEndpoint N e (evenJumpStart hk i) = N (e i).castSucc ∧
      doubledEndpoint N e (evenJumpEnd hk i) = N (e i).succ := by sorry
