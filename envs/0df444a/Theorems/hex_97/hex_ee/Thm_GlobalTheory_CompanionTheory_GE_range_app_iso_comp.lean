-- Prove2me | Theorems.hex_97.hex_ee.Thm_GlobalTheory_CompanionTheory_GE_range_app_iso_comp
-- name    : GlobalTheory.CompanionTheory.GE.range_app_iso_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:32:44.044482+00:00
-- url     : https://prove2.me/theorems/97ee7a2e-5a32-5d0d-b2ac-c3624e4bb06f
-- title:
--   GE: range app iso comp
-- statement:
--   The GE construction uses the range app iso comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealPowerSubobjectSections.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealPowerSubobjectSections.lean#L11-L19

import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE

theorem GlobalTheory.CompanionTheory.GE.range_app_iso_comp {X : Scheme.{0}} {P Q E : X.Modules} (e : P ≅ Q) (f : Q ⟶ E)
    (V : X.Opens) : Set.range ((e.hom ≫ f).app V) = Set.range (f.app V) := by sorry
