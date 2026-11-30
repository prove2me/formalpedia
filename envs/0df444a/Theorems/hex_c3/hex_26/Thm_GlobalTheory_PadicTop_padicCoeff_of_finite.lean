-- Prove2me | Theorems.hex_c3.hex_26.Thm_GlobalTheory_PadicTop_padicCoeff_of_finite
-- name    : GlobalTheory.PadicTop.padicCoeff_of_finite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:31:44.849549+00:00
-- url     : https://prove2.me/theorems/c3267860-17f0-403d-b268-e504aaa9ba0e
-- title:
--   Padic Top: padic Coeff of finite
-- statement:
--   The Padic Top construction uses the padic Coeff of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvrFiniteOverPadicTopologiesExist.lean#L11-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvrFiniteOverPadicTopologiesExist.lean#L11-L84

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_27.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrFiniteOverPadicTopologiesExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PadicTop
open IsLocalRing Topology
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop TopEx)

theorem GlobalTheory.PadicTop.padicCoeff_of_finite {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] [TopologicalSpace O]
    [IsModuleTopology ℤ_[p] O] (hinj : Function.Injective (algebraMap ℤ_[p] O)) : PadicCoeff p O := by sorry
