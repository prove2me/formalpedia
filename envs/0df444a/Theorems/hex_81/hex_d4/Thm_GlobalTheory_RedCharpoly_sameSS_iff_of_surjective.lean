-- Prove2me | Theorems.hex_81.hex_d4.Thm_GlobalTheory_RedCharpoly_sameSS_iff_of_surjective
-- name    : GlobalTheory.RedCharpoly.sameSS_iff_of_surjective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:33:43.090269+00:00
-- url     : https://prove2.me/theorems/81d4aed9-b6d2-5b90-b43e-55d47afa495c
-- title:
--   Red Charpoly: same SS iff of surjective
-- statement:
--   The Red Charpoly construction uses the same SS iff of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SameSSModRepLatRepIff.lean#L157-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SameSSModRepLatRepIff.lean#L157-L185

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

theorem GlobalTheory.RedCharpoly.sameSS_iff_of_surjective (hk : Function.Surjective (algebraMap O k))
    {M W M' W' : Type} [AddCommGroup M] [Module O M] [AddCommGroup W] [Module k W]
    [AddCommGroup M'] [Module O M'] [AddCommGroup W'] [Module k W']
    (π : Representation O G M) (τ : Representation k G W) (e : M ≃+ W)
    (hg : ∀ g x, e (π g x) = τ g (e x)) (hs : ∀ (a : O) x, e (a • x) = algebraMap O k a • e x)
    (π' : Representation O G M') (τ' : Representation k G W') (e' : M' ≃+ W')
    (hg' : ∀ g x, e' (π' g x) = τ' g (e' x)) (hs' : ∀ (a : O) x, e' (a • x) = algebraMap O k a • e' x) :
    SameSS π π' ↔ SameSS τ τ' := by sorry
