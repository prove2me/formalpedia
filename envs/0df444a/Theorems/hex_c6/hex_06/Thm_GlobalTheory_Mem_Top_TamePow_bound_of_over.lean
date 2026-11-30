-- Prove2me | Theorems.hex_c6.hex_06.Thm_GlobalTheory_Mem_Top_TamePow_bound_of_over
-- name    : GlobalTheory.Mem.Top.TamePow.bound_of_over
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:17:58.722172+00:00
-- url     : https://prove2.me/theorems/c606f5a1-69d5-5134-b7d9-c44d8d10607d
-- title:
--   Tame Pow: bound of over
-- statement:
--   The Tame Pow construction uses the bound of over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FourMulRootLt.lean#L36-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FourMulRootLt.lean#L36-L103

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PowEqOfPartEq
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourMulRootLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.TamePow

theorem GlobalTheory.Mem.Top.TamePow.bound_of_over (K : Ctx) (B : Pre) (h : K.Over B) (i : Fin 2) :
    4 * (B.R.m : ℝ) * (B.host.g i : ℝ) ^ ((1 : ℝ) / 4) < (B.host.g i : ℝ) - 1 := by sorry
