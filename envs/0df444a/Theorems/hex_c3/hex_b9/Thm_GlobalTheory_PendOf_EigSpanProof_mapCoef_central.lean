-- Prove2me | Theorems.hex_c3.hex_b9.Thm_GlobalTheory_PendOf_EigSpanProof_mapCoef_central
-- name    : GlobalTheory.PendOf.EigSpanProof.mapCoef_central
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:28:16.192633+00:00
-- url     : https://prove2.me/theorems/c3b9d1b6-2d40-5eb5-ba3a-5a09fa5f0204
-- title:
--   Eig Span Proof: map Coef central
-- statement:
--   The Eig Span Proof construction uses the map Coef central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralActsOnHeckeEigenspaceOfTypeSections.lean#L58-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralActsOnHeckeEigenspaceOfTypeSections.lean#L58-L70

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_4a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionEigenOfLocalisedFormsSection
import Definitions.hex_f8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralActsOnHeckeEigenspaceOfTypeSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.EigSpanProof
variable {R : Type} [CommRing R] {G : Type} [Group G] [Fintype G]

theorem GlobalTheory.PendOf.EigSpanProof.mapCoef_central {S : Type} [CommRing S] (f : R →+* S) (z : MonoidAlgebra R G)
    (hz : z ∈ Subalgebra.center R (MonoidAlgebra R G)) :
    PairedCharacterCondition.mapCoef f z ∈ Subalgebra.center S (MonoidAlgebra S G) := by sorry
