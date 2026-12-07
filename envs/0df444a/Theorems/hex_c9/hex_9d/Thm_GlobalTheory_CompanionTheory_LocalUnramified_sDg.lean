-- Prove2me | Theorems.hex_c9.hex_9d.Thm_GlobalTheory_CompanionTheory_LocalUnramified_sDg
-- name    : GlobalTheory.CompanionTheory.LocalUnramified.sDg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:30.763497+00:00
-- url     : https://prove2.me/theorems/c99d5b8d-aa7c-5a16-acbe-64f9bc365f19
-- title:
--   Local Unramified: s Dg
-- statement:
--   The Local Unramified construction uses the s Dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalUnramifiedDiagonalAction.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalUnramifiedDiagonalAction.lean#L20-L30

import Mathlib
import Definitions.hex_70.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SummableUnitBounds_SBoundOf
import Definitions.hex_06.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedDiagonalAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalUnramified

theorem GlobalTheory.CompanionTheory.LocalUnramified.sDg : Ad3.LU.SDg := by sorry
