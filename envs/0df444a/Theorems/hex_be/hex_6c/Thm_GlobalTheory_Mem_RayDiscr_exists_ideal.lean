-- Prove2me | Theorems.hex_be.hex_6c.Thm_GlobalTheory_Mem_RayDiscr_exists_ideal
-- name    : GlobalTheory.Mem.RayDiscr.exists_ideal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:22:52.268037+00:00
-- url     : https://prove2.me/theorems/be6c9f2a-c65d-563d-87d6-7cbba8ac93ac
-- title:
--   Ray Discr: exists ideal
-- statement:
--   The Ray Discr construction uses the exists ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NatCastMemDifferentIdeal.lean#L16-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NatCastMemDifferentIdeal.lean#L16-L49

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_0e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldFinrankPowPrincipal
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_59.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMemDifferentIdeal
import Theorems.hex_ed.hex_05.Thm_GlobalTheory_FieldSize_RayDegree_exists_ideal
import Theorems.hex_b5.hex_1c.Thm_GlobalTheory_Published_ComplexMultiplicationJSt_exists_ideal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RayDiscr
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem GlobalTheory.Mem.RayDiscr.exists_ideal {L' : Type} [Field L'] [NumberField L'] [Algebra K L'] [Algebra L' L] [IsScalarTower K L' L]
    [IsGalois K L'] {𝔪 : Ideal (𝓞 K)} (h : IsRayField K L 𝔪) (σ : L ≃ₐ[K] L) :
    ∃ I : Ideal (𝓞 K), I ≠ 0 ∧ IsCoprime I 𝔪 ∧ (∀ χ : (L ≃ₐ[K] L) →* ℂˣ, heckeIdeal L χ I = χ σ) ∧
      ∀ χ : (L' ≃ₐ[K] L') →* ℂˣ, heckeIdeal L' χ I = χ (AlgEquiv.restrictNormalHom L' σ) := by sorry
