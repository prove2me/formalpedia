-- Prove2me | Theorems.hex_94.hex_a3.Thm_GlobalTheory_ss_card_le_of_linearIndependent
-- name    : GlobalTheory.ss_card_le_of_linearIndependent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:39:22.997501+00:00
-- url     : https://prove2.me/theorems/94a3cb9d-26ac-5fcf-97af-4902bc75c62e
-- title:
--   Global Theory: ss card le of linear Independent
-- statement:
--   The Global Theory construction uses the ss card le of linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFirstMinimumLowerBoundNearMax.lean#L234-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFirstMinimumLowerBoundNearMax.lean#L234-L253

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_c5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormProdSignMulDetSubmatrixSubOneLe
import Definitions.hex_21.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupLeOfBoundAtThickPoints
import Definitions.hex_dc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsContinuousGramSchmidt
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_75.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFirstMinimumLowerBoundNearMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD Topology
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.ss_card_le_of_linearIndependent (hM2 : MahlerCompactnessCriterion (E := E)) {r : ℕ} (X : DataX E r)
    (la : Wt X.Ψ r) :
    ∃ N : Finset (Frame X.Ψ r), (∀ y ∈ N, y ∈ X.dom) ∧
      (∀ P ∈ X.SS la, ∀ x ∈ X.dom, ∃ y ∈ N, X.pnorm la P x ≤ 4 * X.pnorm la P y) ∧
      (∀ (ι : Type) (P : ι → Frame X.Ψ r → ℂ), (∀ i, P i ∈ X.SS la) →
        LinearIndependent ℂ (fun i => X.dom.domRestrict (P i)) → Cardinal.mk ι ≤ N.card) ∧
      FiniteDimensional ℂ (Submodule.span ℂ
        ((fun P : Frame X.Ψ r → ℂ => X.dom.domRestrict P) '' X.SS la)) ∧
      Module.finrank ℂ (Submodule.span ℂ
        ((fun P : Frame X.Ψ r → ℂ => X.dom.domRestrict P) '' X.SS la)) ≤ N.card := by sorry
