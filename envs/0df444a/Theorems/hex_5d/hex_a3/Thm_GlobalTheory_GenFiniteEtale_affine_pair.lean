-- Prove2me | Theorems.hex_5d.hex_a3.Thm_GlobalTheory_GenFiniteEtale_affine_pair
-- name    : GlobalTheory.GenFiniteEtale.affine_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:06:38.109849+00:00
-- url     : https://prove2.me/theorems/5da38abb-ddea-5928-8cfa-3aad804948a2
-- title:
--   Gen Finite Etale: affine pair
-- statement:
--   The Gen Finite Etale construction uses the affine pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAffineNeighbourhoodExists.lean#L88-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAffineNeighbourhoodExists.lean#L88-L143

import Mathlib
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_e8.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_IsQProjOverOfIsProjOver
import Definitions.hex_0d.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAffineNeighbourhoodExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.GenFiniteEtale
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (π : Y ⟶ X)
  (hη : π (genericPoint Y) = genericPoint X) (hd : π.residueDegree (genericPoint Y) ≠ 0)
include hη hd

theorem GlobalTheory.GenFiniteEtale.affine_pair {V : X.Opens} {W : Y.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (e : W ≤ π ⁻¹ᵁ V) (hy : genericPoint Y ∈ W) :
    letI := (π.appLE V W e).hom.toAlgebra
    Function.Injective (algebraMap Γ(X, V) Γ(Y, W)) ∧ Algebra.IsAlgebraic Γ(X, V) Γ(Y, W) ∧
      Module.finrank Γ(X, V) Γ(Y, W) = π.residueDegree (genericPoint Y) ∧
      (CharZero Γ(X, V) → Algebra.FinitePresentation Γ(X, V) Γ(Y, W) →
        ∃ h : Γ(X, V), h ≠ 0 ∧ ∀ (B' : Type) [CommRing B'] [Algebra Γ(Y, W) B']
          [Algebra Γ(X, V) B'] [IsScalarTower Γ(X, V) Γ(Y, W) B']
          [IsLocalization.Away (algebraMap Γ(X, V) Γ(Y, W) h) B'], Algebra.Etale Γ(X, V) B') := by sorry
