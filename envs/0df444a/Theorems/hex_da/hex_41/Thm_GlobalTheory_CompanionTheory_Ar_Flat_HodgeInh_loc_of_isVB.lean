-- Prove2me | Theorems.hex_da.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_loc_of_isVB
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.loc_of_isVB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:23.582861+00:00
-- url     : https://prove2.me/theorems/da41f679-6b91-4dd4-b763-b8e8563c01b8
-- title:
--   Hodge Inh: loc of is VB
-- statement:
--   The Hodge Inh construction uses the loc of is VB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L554-L560
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L554-L560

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
variable {Ω : Type} [Field Ω] {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.loc_of_isVB {L : Lat ξ Ω} (hL : L.IsVB 1 ⊤) (p : Cpt ξ) : ∃ U : X.Opens, p.1 ∈ U ∧ ∃ t : Ω, t ≠ 0 ∧
    ∀ q : Cpt ξ, q.1 ∈ U → L q = Submodule.span (regAt ξ q) {t} := by sorry
