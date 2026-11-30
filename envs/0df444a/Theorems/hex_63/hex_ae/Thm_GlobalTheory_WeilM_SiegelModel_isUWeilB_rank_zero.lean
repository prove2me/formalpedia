-- Prove2me | Theorems.hex_63.hex_ae.Thm_GlobalTheory_WeilM_SiegelModel_isUWeilB_rank_zero
-- name    : GlobalTheory.WeilM.SiegelModel.isUWeilB_rank_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:46:37.869658+00:00
-- url     : https://prove2.me/theorems/63ae3f2c-a9b6-52e3-abe8-ab6b32cdf639
-- title:
--   Siegel Model: is UWeil B rank zero
-- statement:
--   The Siegel Model construction uses the is UWeil B rank zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L689-L700
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L689-L700

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix ValuativeRel NumberField
open scoped NNReal Topology
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SiegelModel
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]
variable [TopologicalSpace R] [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology R E] {C : TestClass R}
omit [DecidableEq α]

theorem GlobalTheory.WeilM.SiegelModel.isUWeilB_rank_zero (hC : ∀ (κ : Type) [Fintype κ] (a : ℂ), ∀ l ∈ C.adm κ, a • l ∈ C.adm κ) (ψ : AddChar R ℂ) {ξ : E}
    {JA : Matrix α α E} {JB : Matrix β β E} (hB : IsHerm c JB) [IsEmpty α] [IsEmpty κ] (d : Darboux (symp c ξ JA JB) κ)
    {lam : Eˣ →* Circle} (hl : Continuous lam) : IsUWeilB c C ψ ξ JA JB d (lam.comp (h90 c)) (detOm lam JB _) := by sorry
