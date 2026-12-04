-- Prove2me | Theorems.hex_b1.hex_0f.Thm_GlobalTheory_Mem_SJ_kOf_apply_self_on
-- name    : GlobalTheory.Mem.SJ.kOf_apply_self_on
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:16:39.068958+00:00
-- url     : https://prove2.me/theorems/b10fdf9c-c892-589c-b43a-d308f1427967
-- title:
--   SJ: k Of apply self on
-- statement:
--   The SJ construction uses the k Of apply self on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaMapReferenceTupleGoodPartOntoRows.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaMapReferenceTupleGoodPartOntoRows.lean#L9-L13

import Mathlib
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
import Definitions.hex_06.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaMapReferenceTupleGoodPartOntoRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links NumberField GlobalTheory.Mem.SJ
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SJ

theorem GlobalTheory.Mem.SJ.kOf_apply_self_on {K : Type} [Field K] (σ : K →+* ℂ) (a : K) : kOf σ (σ a) = a := by sorry
