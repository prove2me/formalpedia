-- Prove2me | Theorems.hex_7f.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_finrank_Ki
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.finrank_Ki
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:27:55.752391+00:00
-- url     : https://prove2.me/theorems/7f68fc38-1823-47bc-a27c-292c9eac97a4
-- title:
--   Hodge Inh: finrank Ki
-- statement:
--   The Hodge Inh construction uses the finrank Ki property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L578-L580
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L578-L580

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.finrank_Ki : Module.finrank ℚ Ki = 2 := by sorry
