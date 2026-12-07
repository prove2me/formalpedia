-- Prove2me | Theorems.hex_ba.hex_72.Thm_GlobalTheory_SupDescent_inV_of_forall_emb
-- name    : GlobalTheory.SupDescent.inV_of_forall_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:37:33.219215+00:00
-- url     : https://prove2.me/theorems/ba72d8b2-e60b-53bc-aed8-089971c3b868
-- title:
--   Sup Descent: in V of forall emb
-- statement:
--   The Sup Descent construction uses the in V of forall emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspFormIntegralLatticeUnramifiedDescent.lean#L267-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspFormIntegralLatticeUnramifiedDescent.lean#L267-L316

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_56.hex_86.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGoodOfBddAll
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_10.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalSectionBoundedNonzeroMultipleStatement
import Definitions.hex_2f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CdvrExtSt
import Definitions.hex_2b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralFramedPointBaseChangeStable
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameAfterExtIffAnd
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_18.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormIntegralLatticeUnramifiedDescent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GoodPts
open scoped WithZero Pointwise TensorProduct
open GlobalTheory GlobalTheory.SupDescent
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  {la : HeightOneSpectrum (𝓞 K)} {la' : HeightOneSpectrum (𝓞 K')}

theorem GlobalTheory.SupDescent.inV_of_forall_emb [la'.asIdeal.LiesOver la.asIdeal] {d : ℕ} {b : Fin d → 𝓞 K'}
    (hb : ∀ x : Fin d → 𝓞 K, ∑ j, x j • b j ∈ la'.asIdeal → ∀ j, x j ∈ la.asIdeal)
    {T : CDVR} (hT : T.FinRes) {io : K →+* T.Fr} {e : ℕ} (ho : OverLa la T.V io e) (x : Fin d → T.Fr)
    (h : ∀ (T' : CDVR) (i : T.Fr →+* T'.Fr) (e' : ℕ) (σ : K' →+* T'.Fr) (e'' : ℕ), 0 < e' →
      (∀ a : T.Fr, a ≠ 0 → vV T'.V (i a) = (e' : ℤ) * vV T.V a) → T'.FinRes →
      (∀ a : K, σ (algebraMap K K' a) = i (io a)) → OverLa la' T'.V σ e'' → InV T' (∑ j, σ (b j) * i (x j)))
    (m : Fin d) : InV T (x m) := by sorry
