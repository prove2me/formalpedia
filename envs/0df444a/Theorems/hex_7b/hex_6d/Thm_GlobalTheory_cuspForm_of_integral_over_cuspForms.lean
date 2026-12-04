-- Prove2me | Theorems.hex_7b.hex_6d.Thm_GlobalTheory_cuspForm_of_integral_over_cuspForms
-- name    : GlobalTheory.cuspForm_of_integral_over_cuspForms
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:14:19.322278+00:00
-- url     : https://prove2.me/theorems/7b6dc7ed-00a5-5596-9db4-8129f3cc2201
-- title:
--   Global Theory: cusp Form of integral over cusp Forms
-- statement:
--   The Global Theory construction uses the cusp Form of integral over cusp Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CuspFormOfIntegralOverCuspForms.lean#L15-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CuspFormOfIntegralOverCuspForms.lean#L15-L46

import Mathlib
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_47.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivityHolds
import Definitions.hex_52.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CoefficientConvolutionHolds
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BddSecCuspCongr
import Definitions.hex_be.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BddSecPowSuccAndConstTermPowSucc
import Definitions.hex_29.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvalIsHomogeneousMemCuspForms
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsBddSecOfIntegral
import Definitions.hex_ab.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CuspFormOfIntegralOverCuspForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory

theorem GlobalTheory.cuspForm_of_integral_over_cuspForms : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r), ∀ (la : Wt X.Ψ r) (N k m : ℕ) (w : Fin N → Frame X.Ψ r → ℂ) (cf : ℕ → MvPolynomial (Fin N) ℂ) (g : Frame X.Ψ r → ℂ), (∀ i, w i ∈ X.SS la) → 0 < k → (∀ i < m, (cf i).IsHomogeneous ((m - i) * k)) → X.IsSec (k • la) g → (∀ x ∈ X.dom, g x * g x ^ m + ∑ i ∈ Finset.range m, (g x * MvPolynomial.eval (fun s => w s x) (cf i)) * g x ^ i = 0) → g ∈ X.SS (k • la) := by sorry
