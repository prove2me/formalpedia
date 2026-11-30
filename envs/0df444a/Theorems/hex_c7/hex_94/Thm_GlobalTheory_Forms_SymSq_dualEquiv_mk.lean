-- Prove2me | Theorems.hex_c7.hex_94.Thm_GlobalTheory_Forms_SymSq_dualEquiv_mk
-- name    : GlobalTheory.Forms.SymSq.dualEquiv_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:29:58.542683+00:00
-- url     : https://prove2.me/theorems/c794d1f4-17c3-5fb6-8b7e-0c8257ca55d0
-- title:
--   Sym Sq: dual Equiv mk
-- statement:
--   The Sym Sq construction uses the dual Equiv mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L310-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L310-L311

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {S : Type*} [Semiring S] (Y : Type*) [AddCommGroup Y]
open GlobalTheory.Forms.SymSq
variable {Y}
variable {A : Type*} [AddCommGroup A] [Module S A]

theorem GlobalTheory.Forms.SymSq.dualEquiv_mk [Module.Finite ℤ Y] [Module.Free ℤ Y] (y y' : Y) (b : SymLattice Y) :
    dualEquiv Y (mk y y') b = (b : Bil Y ℤ) y y' := by sorry
