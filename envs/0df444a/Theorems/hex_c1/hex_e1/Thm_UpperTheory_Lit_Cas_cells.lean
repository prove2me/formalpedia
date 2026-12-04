-- Prove2me | Theorems.hex_c1.hex_e1.Thm_UpperTheory_Lit_Cas_cells
-- name    : UpperTheory.Lit.Cas.cells
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:16:35.471487+00:00
-- url     : https://prove2.me/theorems/c1e129df-ab59-5cce-8e1f-18221de50341
-- title:
--   Cas: cells
-- statement:
--   The Cas construction uses the cells property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/TCells.lean#L13-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/TCells.lean#L13-L62

import Mathlib
import Definitions.hex_44.hex_c7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_CasselmanSuffTemp
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_ff.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiExteriorTensorSmoothIrreducibleIsIrreducibleStatement
import Definitions.hex_65.hex_a5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TCells
import Theorems.hex_5f.hex_f3.Thm_GlobalTheory_DefLift_AllPlus_jm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas
set_option maxHeartbeats 1000000

theorem UpperTheory.Lit.Cas.cells :
    GlobalTheory.Published.GeometricLemma → GlobalTheory.Published.BernsteinZelevinskyFiniteness → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (h N : ℕ) (δ : Fin h → IrrGL k) (hd : ∑ i, (δ i).1 = N) (x : Fin 2 → IrrGL k) (hx : ∑ j, (x j).1 = N), jm x hx (prodIrr δ hd) ≠ 0 → ∃ (y : Fin h → Fin 2 → IrrGL k) (hr : ∀ i, ∑ j, (y i j).1 = (δ i).1) (hc : ∀ j, ∑ i, (y i j).1 = (x j).1), (∀ i, jm (y i) (hr i) (δ i).rep ≠ 0) ∧ ∀ j, jhMult (x j).rep (prodIrr (fun i => y i j) (hc j)) ≠ 0 := by sorry
