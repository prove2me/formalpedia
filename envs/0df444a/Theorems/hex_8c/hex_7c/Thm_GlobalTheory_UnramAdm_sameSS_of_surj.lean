-- Prove2me | Theorems.hex_8c.hex_7c.Thm_GlobalTheory_UnramAdm_sameSS_of_surj
-- name    : GlobalTheory.UnramAdm.sameSS_of_surj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:13.868908+00:00
-- url     : https://prove2.me/theorems/8c7c2a7d-cb6e-5d6b-9ddc-0ed74355c026
-- title:
--   Unram Adm: same SS of surj
-- statement:
--   The Unram Adm construction uses the same SS of surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleQuotientOfFullRepresentation.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleQuotientOfFullRepresentation.lean#L34-L45

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZl
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_8c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientOfFullRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct Pointwise
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1 H2)
noncomputable section
open GlobalTheory GlobalTheory.UnramAdm
variable {G : Type} [Group G] {LL O : Type} [Field LL] [CommRing O] [Algebra O LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}

theorem GlobalTheory.UnramAdm.sameSS_of_surj [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL] {lam : O}
    (hl : Irreducible lam) (L L' : Lattice (O := O) ρ) {M : Type} [AddCommGroup M] [Module O M]
    (π : Representation O G M) (q : ↥L.T →ₗ[O] M) (hs : Function.Surjective q)
    (hk : LinearMap.ker q = lam • (⊤ : Submodule O ↥L.T)) (hq : ∀ g x, q (latRep L g x) = π g (q x)) :
    SameSS (modRep (latRep L') lam) π := by sorry
