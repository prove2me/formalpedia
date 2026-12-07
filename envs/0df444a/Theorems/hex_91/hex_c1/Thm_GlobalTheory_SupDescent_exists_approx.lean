-- Prove2me | Theorems.hex_91.hex_c1.Thm_GlobalTheory_SupDescent_exists_approx
-- name    : GlobalTheory.SupDescent.exists_approx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:37:56.608311+00:00
-- url     : https://prove2.me/theorems/91c1199f-447b-5091-901a-5312722556f3
-- title:
--   Sup Descent: exists approx
-- statement:
--   The Sup Descent construction uses the exists approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspFormIntegralLatticeUnramifiedDescent.lean#L204-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspFormIntegralLatticeUnramifiedDescent.lean#L204-L265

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

theorem GlobalTheory.SupDescent.exists_approx (hv : ∀ x : K, vLa la' (algebraMap K K' x) = vLa la x) {d : ℕ} {b : Fin d → 𝓞 K'}
    (hb : ∀ a : 𝓞 K', ∃ x : Fin d → 𝓞 K, a - ∑ j, x j • b j ∈ la'.asIdeal) (a : K') {κ : K} (hκ : κ ≠ 0) :
    ∃ (x : Fin d → K) (r : K'), la'.valuation K' r ≤ 1 ∧
      a = ∑ j, algebraMap K K' (x j) * b j + r * algebraMap K K' κ := by sorry
