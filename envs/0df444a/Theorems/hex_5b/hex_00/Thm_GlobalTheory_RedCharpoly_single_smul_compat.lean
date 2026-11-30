-- Prove2me | Theorems.hex_5b.hex_00.Thm_GlobalTheory_RedCharpoly_single_smul_compat
-- name    : GlobalTheory.RedCharpoly.single_smul_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:33:47.375611+00:00
-- url     : https://prove2.me/theorems/5b00737c-bec3-5ef4-bac4-8e7966600940
-- title:
--   Red Charpoly: single smul compat
-- statement:
--   The Red Charpoly construction uses the single smul compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SameSSModRepLatRepIff.lean#L139-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SameSSModRepLatRepIff.lean#L139-L155

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfFiniteDimensional
import Definitions.hex_80.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittSemisimpleMatrixRepresentationsStatement
import Definitions.hex_be.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSSModRepLatRepIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RedCharpoly
variable {O k G : Type} [CommRing O] [CommRing k] [Algebra O k] [Group G]

theorem GlobalTheory.RedCharpoly.single_smul_compat {M W : Type} [AddCommGroup M] [Module O M] [AddCommGroup W] [Module k W]
    (π : Representation O G M) (τ : Representation k G W) (e : π.asModule ≃+ τ.asModule)
    (hg : ∀ g (x : M), e (π g x) = τ g (e x))
    (hs : ∀ (a : O) (x : M), e (a • x) = (algebraMap O k a • (show W from e x) : W)) (g : G) (a : O) (x : π.asModule) :
    e ((MonoidAlgebra.single g a : MonoidAlgebra O G) • x) =
      (MonoidAlgebra.single g (algebraMap O k a) : MonoidAlgebra k G) • e x := by sorry
