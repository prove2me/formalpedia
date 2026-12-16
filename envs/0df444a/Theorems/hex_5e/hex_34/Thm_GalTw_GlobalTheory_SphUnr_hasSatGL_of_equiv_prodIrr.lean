-- Prove2me | Theorems.hex_5e.hex_34.Thm_GalTw_GlobalTheory_SphUnr_hasSatGL_of_equiv_prodIrr
-- name    : GalTw.GlobalTheory.SphUnr.hasSatGL_of_equiv_prodIrr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:09:09.024113+00:00
-- url     : https://prove2.me/theorems/5e34c295-6db1-596f-9bf5-49c84b6ae701
-- title:
--   Sph Unr: has Sat GL of equiv prod Irr
-- statement:
--   The Sph Unr construction uses the has Sat GL of equiv prod Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalGaloisCompatibility/ToralDeRham/LocalComponentsOfSmoothCharacters.lean#L124-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalGaloisCompatibility/ToralDeRham/LocalComponentsOfSmoothCharacters.lean#L124-L146

import Mathlib
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubquotientProdIrrUc
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_e8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LanglandsQuotientOfSpehTypeProductIsL
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupercuspidalSupportTwistNuCharacters
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_7a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitarisableOfIsLocCompCusp
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitaryTwistAbsPow
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_c2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubquotSmIndCongr
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharCMEtaLocalEqNegOnePowValInert
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_4c.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalGaloisCompatibility_Chl
import Definitions.hex_ce.hex_16.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalGaloisCompatibility_ToralDeRham_LocalComponentsOfSmoothCharacters
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GalTw
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalCut GlobalTheory.RoadU GlobalTheory.AboveL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GalTw.GlobalTheory GalTw.GlobalTheory.SphUnr
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))

theorem GalTw.GlobalTheory.SphUnr.hasSatGL_of_equiv_prodIrr {n h : ℕ} (σ : SmIrr (GL (Fin n) (w.adicCompletion E)))
    (ζ : Fin h → ((w.adicCompletion E)ˣ →* ℂˣ)) (hζ : ∀ i, IsSmoothChar (ζ i))
    (hd : ∑ i, (IrrGL.ofChar (ζ i) (hζ i)).1 = n)
    (φ : Nonempty (σ.ρ.Equiv (prodIrr (fun i => IrrGL.ofChar (ζ i) (hζ i)) hd)))
    (hunr : ∀ i (x : (w.adicCompletion E)ˣ), Valued.v (x : w.adicCompletion E) = 1 → ζ i x = 1)
    (ϖ : (w.adicCompletion E)ˣ) (hϖ : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1 : ℤ)) :
    GlobalTheory.LFun.HasSatGL w σ.ρ (Finset.univ.val.map fun i => ζ i ϖ) := by sorry
