-- Prove2me | Theorems.hex_a1.hex_17.Thm_GlobalTheory_RightEnd_aeval_eigen
-- name    : GlobalTheory.RightEnd.aeval_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:47:30.020993+00:00
-- url     : https://prove2.me/theorems/a1175595-8707-52e6-85b0-517b465912f9
-- title:
--   Right End: aeval eigen
-- statement:
--   The Right End construction uses the aeval eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L27-L29

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_4d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.RightEnd
open Polynomial
variable {G V Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]

theorem GlobalTheory.RightEnd.aeval_eigen (z : Module.End ℂ V) (c : ℂ) (v : V) (h : z v = c • v) (q : ℂ[X]) :
    aeval z q v = q.eval c • v := by sorry
