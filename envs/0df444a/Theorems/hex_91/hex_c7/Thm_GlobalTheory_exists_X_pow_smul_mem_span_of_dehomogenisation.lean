-- Prove2me | Theorems.hex_91.hex_c7.Thm_GlobalTheory_exists_X_pow_smul_mem_span_of_dehomogenisation
-- name    : GlobalTheory.exists_X_pow_smul_mem_span_of_dehomogenisation
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:19.920788+00:00
-- url     : https://prove2.me/theorems/91c7160d-79a8-5055-8084-98bd4d6fde58
-- title:
--   Global Theory: exists X pow smul mem span of dehomogenisation
-- statement:
--   The Global Theory construction uses the exists X pow smul mem span of dehomogenisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsHomogeneousFormEqHighPowerSection.lean#L19-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsHomogeneousFormEqHighPowerSection.lean#L19-L60

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_96.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsDehomogenisationTwistedChartStatement
import Definitions.hex_85.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsXPowSmulEqZeroOfEqXSubOneSmul
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulOfTwCoord
import Definitions.hex_61.hex_52.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemSpanOfSaturatingOfLe
import Definitions.hex_9a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomogeneousFormEqHighPowerSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory

theorem GlobalTheory.exists_X_pow_smul_mem_span_of_dehomogenisation {ι : Type} {R : Type} [CommRing R]
    {G : Type} [AddCommGroup G] [Module R G] [Module (MvPolynomial ι R) G]
    [IsScalarTower R (MvPolynomial ι R) G] (𝒢 : ℤ → Submodule R G) [PolyGradedSMul ι 𝒢]
    [Decomposition 𝒢] (i : ι) {B N : Type} [CommRing B] [AddCommGroup N] [Module B N]
    {π : MvPolynomial ι R →+* B} (hπ : Function.Surjective π) (hi : π (MvPolynomial.X i) = 1)
    (ε : G →ₛₗ[π] N)
    (hker : ∀ n, ∀ y ∈ 𝒢 n, ε y = 0 →
      ∃ k : ℕ, (MvPolynomial.X i : MvPolynomial ι R) ^ k • y = 0)
    {g : G} (hg : g ∈ 𝒢 0) (hgen : ∀ z : N, ∃ b : B, z = b • ε g)
    (K : Submodule (MvPolynomial ι R) G) (hK : g ∈ K) (y : G) :
    ∃ k : ℕ, (MvPolynomial.X i : MvPolynomial ι R) ^ k • y ∈ K := by sorry
