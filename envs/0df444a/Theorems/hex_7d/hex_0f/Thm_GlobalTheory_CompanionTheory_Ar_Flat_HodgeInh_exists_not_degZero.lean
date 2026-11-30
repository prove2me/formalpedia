-- Prove2me | Theorems.hex_7d.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_exists_not_degZero
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.exists_not_degZero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:10:13.977643+00:00
-- url     : https://prove2.me/theorems/7d0f67d9-adb4-568b-98b5-03f0503334eb
-- title:
--   Hodge Inh: exists not deg Zero
-- statement:
--   The Hodge Inh construction uses the exists not deg Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L712-L717
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L712-L717

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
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

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.exists_not_degZero : ∃ (X : Scheme.{0}) (Ω : Type) (_ : Field Ω) (σ : Ki →+* Ω) (ξ : Spec (CommRingCat.of Ω) ⟶ X) (ϖ : Ω)
    (L : Lat ξ Ω) (𝓗 : HodgeLat L (scal Ω (chi σ)) cj 1), IsCptGen ξ ∧ ¬ 𝓗.DegZero σ ϖ := by sorry
