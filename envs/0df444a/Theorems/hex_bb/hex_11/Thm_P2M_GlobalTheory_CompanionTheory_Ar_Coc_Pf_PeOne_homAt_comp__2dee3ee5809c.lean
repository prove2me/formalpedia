-- Prove2me | Theorems.hex_bb.hex_11.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Coc_Pf_PeOne_homAt_comp__2dee3ee5809c
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Coc_Pf_PeOne_homAt_comp__2dee3ee5809c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:54:10.480046+00:00
-- url     : https://prove2.me/theorems/bb11cfe1-6457-5d6d-8317-f6ea0ff2960e
-- title:
--   P2 M Global Theory Companion Theory Ar Coc Pf Pe One hom At comp  2dee3ee5809c: P2 M Global Theory Companion Theory Ar Coc Pf Pe One hom At comp  2dee3ee5809c
-- statement:
--   The P2 M Global Theory Companion Theory Ar Coc Pf Pe One hom At comp  2dee3ee5809c construction uses the P2 M Global Theory Companion Theory Ar Coc Pf Pe One hom At comp  2dee3ee5809c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GermFrobeniusTorsionSection.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GermFrobeniusTorsionSection.lean#L13-L18

import Mathlib
import Definitions.hex_65.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JetLeftMem
import Definitions.hex_3c.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermFrobeniusTorsionJetStatement
import Definitions.hex_f4.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermFrobeniusTorsionSection
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.Pf GlobalTheory.CompanionTheory.Ar.Coc.Pf.PeOne

theorem P2M_GlobalTheory_CompanionTheory_Ar_Coc_Pf_PeOne_homAt_comp__2dee3ee5809c {X : Scheme.{0}} {S : Type} [CommRing S] (x0 : Sp S ⟶ X) {A B C : Type} [CommRing A] [Algebra S A]
    [CommRing B] [Algebra S B] [CommRing C] [Algebra S C] (f : A →ₐ[S] B) (g : B →ₐ[S] C) :
    homAt x0 (g.comp f) = homAt x0 g ≫ homAt x0 f := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Coc».«Pf».«PeOne».«homAt_comp'» := P2M_GlobalTheory_CompanionTheory_Ar_Coc_Pf_PeOne_homAt_comp__2dee3ee5809c
