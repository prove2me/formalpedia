-- Prove2me | Theorems.hex_ab.hex_d8.Thm_GlobalTheory_LatSumCmp_exists_equiv
-- name    : GlobalTheory.LatSumCmp.exists_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:40:03.298987+00:00
-- url     : https://prove2.me/theorems/abd8bcda-2a04-5b3f-b806-b768e37caa2c
-- title:
--   Lat Sum Cmp: exists equiv
-- statement:
--   The Lat Sum Cmp construction uses the exists equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscCmUniformization.lean#L147-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscCmUniformization.lean#L147-L203

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscCmUniformization
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ef.hex_29.Thm_GlobalTheory_Ex_AbPartIso_exists_equiv
import Theorems.hex_27.hex_de.Thm_GlobalTheory_FamAlg_exists_equiv
import Theorems.hex_a8.hex_14.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OmegaFactorization_eisClass_mk
import Theorems.hex_64.hex_1a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OmegaFactorization_latM_eq_dual
import Theorems.hex_d1.hex_2c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OmegaFactorization_latPt_ne_zero
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_7b.hex_c2.Thm_GlobalTheory_KeyFam_SamePeriod_exists_equiv
import Theorems.hex_21.hex_81.Thm_GlobalTheory_MatchRigid_exists_equiv
import Theorems.hex_cc.hex_d3.Thm_GlobalTheory_OneBasis_Bridge_exists_equiv
import Theorems.hex_e1.hex_8e.Thm_GlobalTheory_PerGam_exists_equiv
import Theorems.hex_0b.hex_4d.Thm_GlobalTheory_PowSections_exists_equiv
import Theorems.hex_6f.hex_31.Thm_GlobalTheory_RigidGeneric_exists_equiv
import Theorems.hex_30.hex_70.Thm_GlobalTheory_SS_ModelPoints_exists_equiv
import Theorems.hex_23.hex_43.Thm_GlobalTheory_SecMove_exists_equiv
import Theorems.hex_d1.hex_01.Thm_GlobalTheory_SectionAut_exists_equiv
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_95.hex_e6.Thm_GlobalTheory_ThetaAct_exists_equiv
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
  IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum polydisc defCoord cWt)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatSumCmp
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (LatPair latRel eisClass eisTerm latPt latM_eq_dual eisClass_mk latPt_ne_zero)
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]

theorem GlobalTheory.LatSumCmp.exists_equiv (φ : I → E →+* ℂ) (z : I → ℂ) (hz : z ∈ polydisc I) (ue : Fin (Module.finrank ℚ (FR E)) ≃ I)
    (e : Fin (Module.finrank ℚ (FR E)) ≃ (FR E →+* ℝ)) (he : ∀ j (x : FR E), (e j x : ℂ) = φ (ue j) (x : E))
    (τ : (FR E →+* ℝ) → ℂ) (hτ : τ ∈ halfSpace (FR E)) (lam : Fin (Module.finrank ℚ (FR E)) → ℂ)
    (hlam : ∀ j, lam j ≠ 0) (𝔞 𝔟 : FracId (FR E)) (L : Set E)
    (hLu : ∀ u : (OF E)ˣ, ∀ x ∈ L, algebraMap (OF E) E (u : OF E) * x ∈ L)
    (hL : ∀ w, (∃ x ∈ L, w = wPt φ z ue x) ↔ ∃ m ∈ dualLat 𝔞, ∃ β ∈ 𝔟.elt, w = vPt e τ lam (m, β)) :
    ∃ ψ : modUnits L ≃ Quotient (latRel 𝔞 𝔟), ∀ q, ∃ p : LatPair 𝔞 𝔟, ψ q = Quotient.mk _ p ∧
      wPt φ z ue q.1.out = vPt e τ lam p.1 := by sorry
