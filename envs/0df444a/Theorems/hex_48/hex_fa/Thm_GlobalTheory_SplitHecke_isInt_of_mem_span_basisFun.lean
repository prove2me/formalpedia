-- Prove2me | Theorems.hex_48.hex_fa.Thm_GlobalTheory_SplitHecke_isInt_of_mem_span_basisFun
-- name    : GlobalTheory.SplitHecke.isInt_of_mem_span_basisFun
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:14:56.060254+00:00
-- url     : https://prove2.me/theorems/48fae73f-a593-5810-979b-a77fd61d5ebf
-- title:
--   Split Hecke: is Int of mem span basis Fun
-- statement:
--   The Split Hecke construction uses the is Int of mem span basis Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GlIntegralInvMulOfLatticeMapEq.lean#L12-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GlIntegralInvMulOfLatticeMapEq.lean#L12-L30

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlIntegralInvMulOfLatticeMapEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SplitHecke
open Matrix
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ}

theorem GlobalTheory.SplitHecke.isInt_of_mem_span_basisFun {w : Fin r → K}
    (hw : w ∈ Submodule.span O (Set.range (Pi.basisFun K (Fin r)))) (i : Fin r) :
    IsInt O (w i) := by sorry
