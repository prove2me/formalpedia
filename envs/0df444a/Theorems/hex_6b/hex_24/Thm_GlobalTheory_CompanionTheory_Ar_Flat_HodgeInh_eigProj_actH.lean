-- Prove2me | Theorems.hex_6b.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_eigProj_actH
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.eigProj_actH
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:27:47.178836+00:00
-- url     : https://prove2.me/theorems/6b240eb5-d054-4f0b-8591-3ddf89234264
-- title:
--   Hodge Inh: eig Proj act H
-- statement:
--   The Hodge Inh construction uses the eig Proj act H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L397-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L397-L408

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
variable {Ω : Type} [Field Ω] {E : Type} [Field E] [NumberField E]
variable (σ : E →+* Ω) (bar : 𝓞 E ≃+* 𝓞 E) (ω : 𝓞 E)

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.eigProj_actH (hω : ω - bar ω ≠ 0) (y : Ω × Module.Dual Ω Ω) :
    HT.eigProj (actH σ bar) σ y = (y.1, 0) := by sorry
