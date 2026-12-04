-- Prove2me | Theorems.hex_7e.hex_ca.Thm_ReciprocityTheory_AnForm_R_algRes_of_logResStC
-- name    : ReciprocityTheory.AnForm.R.algRes_of_logResStC
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:18:36.660104+00:00
-- url     : https://prove2.me/theorems/7eca781a-9faf-55b2-a90e-58cca7ec7b88
-- title:
--   R: alg Res of log Res St C
-- statement:
--   The R construction uses the alg Res of log Res St C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/SchemeRes.lean#L65-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/SchemeRes.lean#L65-L76

import Definitions.hex_b6.hex_69.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsSncDataW
import Definitions.hex_20.hex_53.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WeightedSieveThreeParameter
import Definitions.hex_f2.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_NormEvalLeOfVarsSubset
import Definitions.hex_c9.hex_a1.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WCharts
import Definitions.hex_07.hex_ae.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_NeZeroOfSpanEqMaximalIdeal
import Definitions.hex_77.hex_46.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_SchemeRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}

theorem ReciprocityTheory.AnForm.R.algRes_of_logResStC (hQ : FinalTheorems.FinTypeQE)
    (P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)) (e : ℕ)
    (hP : IsMultiHomogIdeal P) (hrad : P.IsRadical) (hD : IsMultiHomogIdeal D)
    (hcomp : ∀ Q ∈ P.minimalPrimes, IsRelevant Q → ¬ D ≤ Q)
    (hsing : ∀ (p : (k : K) → ι k) (z : (Σ k, ι k) → ℂ), (∀ h ∈ chartIdeal P p, eval z h = 0) →
      ¬ IsRegularLocalRing (locAt (chartIdeal P p) z) → ∀ f ∈ D, eval z f = 0)
    (hdim : ∀ (p : (k : K) → ι k) (z : (Σ k, ι k) → ℂ), (∀ h ∈ chartIdeal P p, eval z h = 0) →
      ringKrullDim (locAt (chartIdeal P p) z) = e)
    (hL : FinalTheorems.LogResStC (projX P hP) (projB P D hP)) :
    Nonempty (AlgRes ι P D e) := by sorry
