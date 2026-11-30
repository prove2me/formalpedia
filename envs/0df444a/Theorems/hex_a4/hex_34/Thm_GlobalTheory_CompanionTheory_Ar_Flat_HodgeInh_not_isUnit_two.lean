-- Prove2me | Theorems.hex_a4.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_not_isUnit_two
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.not_isUnit_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:29:58.173342+00:00
-- url     : https://prove2.me/theorems/a434a5b0-b09c-4cf2-ae11-68e2b9aff401
-- title:
--   Hodge Inh: not is Unit two
-- statement:
--   The Hodge Inh construction uses the not is Unit two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L620-L625
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L620-L625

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.not_isUnit_two : ¬ IsUnit (2 : 𝓞 Ki) := by sorry
