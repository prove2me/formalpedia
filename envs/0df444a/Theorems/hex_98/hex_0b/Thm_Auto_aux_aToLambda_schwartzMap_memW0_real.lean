-- Prove2me | Theorems.hex_98.hex_0b.Thm_Auto_aux_aToLambda_schwartzMap_memW0_real
-- name    : Auto.aux_aToLambda.schwartzMap_memW0_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:11:42.474777+00:00
-- url     : https://prove2.me/theorems/980b1227-2429-5d1f-8e04-0bd4ca2d1eaf
-- title:
--   aux a To Lambda: schwartz Map mem W0 real
-- statement:
--   The aux a To Lambda construction uses the schwartz Map mem W0 real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L309-L319
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L309-L319

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}

theorem Auto.aux_aToLambda.schwartzMap_memW0_real (phi : SchwartzMap ℝ ℝ) : Auto.MemW0 phi := by sorry
