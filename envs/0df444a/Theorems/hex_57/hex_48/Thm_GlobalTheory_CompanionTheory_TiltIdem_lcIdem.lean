-- Prove2me | Theorems.hex_57.hex_48.Thm_GlobalTheory_CompanionTheory_TiltIdem_lcIdem
-- name    : GlobalTheory.CompanionTheory.TiltIdem.lcIdem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:44:52.663511+00:00
-- url     : https://prove2.me/theorems/5748135a-5828-552e-a9e7-4b8ea2d11bf9
-- title:
--   Tilt Idem: lc Idem
-- statement:
--   The Tilt Idem construction uses the lc Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIdem.lean#L82-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIdem.lean#L82-L89

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_31.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiltIdem
variable {B R : Type} [CommRing B] [CommRing R]

theorem GlobalTheory.CompanionTheory.TiltIdem.lcIdem : CrystallineSemistableComparison.E.LcIdem := by sorry
