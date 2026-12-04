-- Prove2me | Theorems.hex_b1.hex_c9.Thm_GlobalTheory_Mem_SJ_relMat_self_on
-- name    : GlobalTheory.Mem.SJ.relMat_self_on
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:17:25.906483+00:00
-- url     : https://prove2.me/theorems/b1c99e66-c450-546c-a277-69b351127c3d
-- title:
--   SJ: rel Mat self on
-- statement:
--   The SJ construction uses the rel Mat self on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaMapReferenceTupleGoodPartOntoRows.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaMapReferenceTupleGoodPartOntoRows.lean#L15-L23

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

theorem GlobalTheory.Mem.SJ.relMat_self_on {E : Type} [AddCommGroup E] [Module ℂ E] {n : ℕ} (f : (Fin n → ℂ) →ₗ[ℂ] E)
    (hf : Function.Injective f) : relMat f f = 1 := by sorry
