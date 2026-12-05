-- Prove2me | Theorems.hex_98.hex_ea.Thm_GlobalTheory_CompanionTheory_GE_idealSheafData_wellFoundedGT
-- name    : GlobalTheory.CompanionTheory.GE.idealSheafData_wellFoundedGT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:46:48.636086+00:00
-- url     : https://prove2.me/theorems/98ea9ebf-891f-5cea-8b8f-5a83c724c09b
-- title:
--   GE: ideal Sheaf Data well Founded GT
-- statement:
--   The GE construction uses the ideal Sheaf Data well Founded GT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealSheafWellFoundedGt.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealSheafWellFoundedGt.lean#L8-L38

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_03.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealSheafWellFoundedGt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE

theorem GlobalTheory.CompanionTheory.GE.idealSheafData_wellFoundedGT :
    ∀ {X : Scheme.{0}} [IsNoetherian X], WellFoundedGT X.IdealSheafData := by sorry
