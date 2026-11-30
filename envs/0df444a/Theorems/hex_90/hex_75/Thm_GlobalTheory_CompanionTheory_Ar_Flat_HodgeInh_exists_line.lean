-- Prove2me | Theorems.hex_90.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_exists_line
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.exists_line
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:04:50.813575+00:00
-- url     : https://prove2.me/theorems/9075ebde-0c98-4fca-a203-132f09656b3d
-- title:
--   Hodge Inh: exists line
-- statement:
--   The Hodge Inh construction uses the exists line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L659-L710
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L659-L710

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_bc.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Lat_exists_line

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
open HodgeDeterminantLattice
attribute [local instance] cyc
attribute [local instance] cm
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.exists_line (o : Type) [CommRing o] [IsDomain o] [Algebra Ki o] (k : Type) [Field k] [Algebra o k] (ϖ : o)
    (hϖ : algebraMap o k ϖ = 0) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra o Ω) (σ : Ki →+* Ω) (ξ : Spec (CommRingCat.of Ω) ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 1)) o)), IsCptGen ξ ∧ ∀ d : ℕ, d ≠ 0 →
      ∃ (L : Lat ξ Ω) (𝓗 : HodgeLat L (scal Ω (chi σ)) cj 1), ¬ 𝓗.DegZero σ (algebraMap o Ω ϖ) := by sorry
