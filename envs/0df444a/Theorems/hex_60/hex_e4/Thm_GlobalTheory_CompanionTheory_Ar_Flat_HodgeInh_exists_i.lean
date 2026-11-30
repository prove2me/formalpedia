-- Prove2me | Theorems.hex_60.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_exists_i
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.exists_i
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:28:43.245323+00:00
-- url     : https://prove2.me/theorems/60e4fbfe-0bac-4ff7-84e5-8ba7c9035042
-- title:
--   Hodge Inh: exists i
-- statement:
--   The Hodge Inh construction uses the exists i property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L582-L618
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L582-L618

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.exists_i : ∃ ω : 𝓞 Ki, ω - cj ω = 2 * ω ∧ ω ≠ 0 ∧ ∀ a, ω - cj ω ∣ a - cj a := by sorry
