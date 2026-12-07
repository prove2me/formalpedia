-- Prove2me | Theorems.hex_c3.hex_e2.Thm_GlobalTheory_SupDescent_le_one_of_forall_conj
-- name    : GlobalTheory.SupDescent.le_one_of_forall_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:37:04.651712+00:00
-- url     : https://prove2.me/theorems/c3e2fff3-8087-5fa7-bc35-83a63eeb2701
-- title:
--   Sup Descent: le one of forall conj
-- statement:
--   The Sup Descent construction uses the le one of forall conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspFormIntegralLatticeUnramifiedDescent.lean#L53-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspFormIntegralLatticeUnramifiedDescent.lean#L53-L102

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
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

theorem GlobalTheory.SupDescent.le_one_of_forall_conj {F ι : Type} [Field F] [Fintype ι] (v : Valuation F ℤᵐ⁰)
    (la : HeightOneSpectrum (𝓞 K)) (μ : HeightOneSpectrum (𝓞 L)) [μ.asIdeal.LiesOver la.asIdeal] (σ : L →+* F)
    (h1 : ∀ a : 𝓞 L, v (σ a) ≤ 1) (h2 : ∀ a : 𝓞 L, v (σ a) < 1 ↔ a ∈ μ.asIdeal) (b : ι → 𝓞 L)
    (hb : ∀ x : ι → 𝓞 K, ∑ j, x j • b j ∈ μ.asIdeal → ∀ j, x j ∈ la.asIdeal) (x : ι → F)
    (h : ∀ g : L ≃ₐ[K] L, g • μ.asIdeal = μ.asIdeal → v (∑ j, σ (g (b j)) * x j) ≤ 1) (m : ι) : v (x m) ≤ 1 := by sorry
