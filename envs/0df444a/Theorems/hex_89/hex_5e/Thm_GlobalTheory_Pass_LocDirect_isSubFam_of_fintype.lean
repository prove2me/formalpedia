-- Prove2me | Theorems.hex_89.hex_5e.Thm_GlobalTheory_Pass_LocDirect_isSubFam_of_fintype
-- name    : GlobalTheory.Pass.LocDirect.isSubFam_of_fintype
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:13:00.041435+00:00
-- url     : https://prove2.me/theorems/895e5d57-9c94-52f3-8ee0-8cbe5efa64bf
-- title:
--   Loc Direct: is Sub Fam of fintype
-- statement:
--   The Loc Direct construction uses the is Sub Fam of fintype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftAllOfBlochKatoLiftingFamilyAtPlace.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftAllOfBlochKatoLiftingFamilyAtPlace.lean#L10-L20

import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_35.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftAllOfBlochKatoLiftingFamilyAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.LocDirect

theorem GlobalTheory.Pass.LocDirect.isSubFam_of_fintype {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {ι : Type} {k : ℕ} (Ms : ι → (G →* Matrix (Fin k) (Fin k) LL)) (W : GRep G Qp LL O)
    {κ : Type} [Fintype κ] (x : κ → ι) (p : κ → W.V →ₗ[LL] (Fin k → LL))
    (h1 : ∀ j g v, p j (W.ρ g v) = (Ms (x j) g).mulVec (p j v)) (h2 : ∀ v, (∀ j, p j v = 0) → v = 0) :
    IsSubFam Ms W := by sorry
