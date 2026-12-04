-- Prove2me | Theorems.hex_62.hex_c6.Thm_GlobalTheory_CompanionTheory_TBOne_cob_of_rational
-- name    : GlobalTheory.CompanionTheory.TBOne.cob_of_rational
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:09:37.264661+00:00
-- url     : https://prove2.me/theorems/62c62929-eec1-5dfc-94f4-d011a41b07b3
-- title:
--   TBOne: cob of rational
-- statement:
--   The TBOne construction uses the cob of rational property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SesLatticeTrivialQuotient.lean#L293-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SesLatticeTrivialQuotient.lean#L293-L337

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Definitions.hex_31.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalKsOfGood
import Definitions.hex_68.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamSubrepQuotientAndStrictness
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_d5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesLatticeTrivialQuotient
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TBOne
open TensorProduct Module GlobalTheory.InvariantLift
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
set_option maxHeartbeats 4000000

theorem GlobalTheory.CompanionTheory.TBOne.cob_of_rational (AI : LocAinf l P) (K LL : FinExt l)
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (f : ↥(GK K) → ↥T.L.T)
    (e j : ℕ) (hle : Gj K j ≤ GK K)
    (one : ↥(Mxi (AinfSub l) (xiU AI) 0))
    (β : ↥(Mxi (AinfSub l) (xiU AI) 0) →+ P.R.BdR)
    (b1 : ∀ (c : ℤ_[l]) m, β (c • m) = algebraMap ℤ_[l] ℚ_[l] c • β m)
    (b3 : ∀ m, β m ∈ (P.PD K).Fil ((e : ℤ) + 1) ↔
      (m : WCb l) ∈ Mxi (AinfSub l) (xiU AI) ((e : ℤ) + 1))
    (b4 : ∀ x ∈ (P.PD K).Fil 0, ∃ (k : ℕ) (m : ↥(Mxi (AinfSub l) (xiU AI) 0)),
        algebraMap ℤ_[l] ℚ_[l] (l : ℤ_[l]) ^ k • x - β m ∈ (P.PD K).Fil ((e : ℤ) + 1))
    (b5 : ∀ (g : GQ l) (m m' : ↥(Mxi (AinfSub l) (xiU AI) 0)), (m' : WCb l) = AI.actWCbHom g m →
        β m' = P.actQdR g (β m))
    (hβ1 : β one = 1)
    (w : T.V ⊗[ℚ_[l]] P.R.BdR) (hwF : w ∈ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) 0)
    (hcob : ∀ g : ↥(GK K), actVdR (P.PD K) T.ρ g w - w = (f g : T.V) ⊗ₜ[ℚ_[l]] (1 : P.R.BdR)) :
    letI := zlMod LL T
    ∃ k : ℕ, IsCob (repQ AI (Gj K j) ((actTZ LL T).comp (Subgroup.inclusion hle)) 0 ((e : ℤ) + 1))
      (fun g => (l : ℤ_[l]) ^ k • (f (Subgroup.inclusion hle g) ⊗ₜ[ℤ_[l]]
        (Submodule.Quotient.mk one : Qab (AinfSub l) (xiU AI) 0 ((e : ℤ) + 1)))) := by sorry
