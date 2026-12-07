-- Prove2me | Theorems.hex_c3.hex_56.Thm_P2M_GlobalTheory_CompanionTheory_Gaga_gensBdd_eval__a5795f91c532
-- name    : P2M_GlobalTheory_CompanionTheory_Gaga_gensBdd_eval__a5795f91c532
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:31:03.302686+00:00
-- url     : https://prove2.me/theorems/c3564346-e274-5a61-9c95-9203b40eb108
-- title:
--   P2 M Global Theory Companion Theory Gaga gens Bdd eval  a5795f91c532: P2 M Global Theory Companion Theory Gaga gens Bdd eval  a5795f91c532
-- statement:
--   The P2 M Global Theory Companion Theory Gaga gens Bdd eval  a5795f91c532 construction uses the P2 M Global Theory Companion Theory Gaga gens Bdd eval  a5795f91c532 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RegularFunctionPolynomialGrowth.lean#L107-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RegularFunctionPolynomialGrowth.lean#L107-L134

import Mathlib
import Definitions.hex_29.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SerreHolomorphicSectionsHolds
import Definitions.hex_a9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactSpacePts
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_4a.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffineOpenAndIsPushout
import Definitions.hex_35.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RegularFunctionPolynomialGrowth
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts
open CategoryTheory.Limits ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Gaga
variable {Y : Scheme.{0}} {p : Y ⟶ Sp ℂ}
variable {V W : Y.Opens} {n : ℕ} {u : Fin n → Γ(Y, V)}

theorem P2M_GlobalTheory_CompanionTheory_Gaga_gensBdd_eval__a5795f91c532 (f : MvPolynomial (Fin n) ℂ) (b : Γ(Y, W)) :
    GensBdd V W u fun y => ev p (RingHom.id ℂ) V (MvPolynomial.eval₂Hom (algX p V) u f) y *
      ev p (RingHom.id ℂ) W b y := by sorry

alias «GlobalTheory».«CompanionTheory».«Gaga».«gensBdd_eval₂» := P2M_GlobalTheory_CompanionTheory_Gaga_gensBdd_eval__a5795f91c532
