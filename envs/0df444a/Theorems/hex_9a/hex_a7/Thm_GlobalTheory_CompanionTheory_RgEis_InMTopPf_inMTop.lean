-- Prove2me | Theorems.hex_9a.hex_a7.Thm_GlobalTheory_CompanionTheory_RgEis_InMTopPf_inMTop
-- name    : GlobalTheory.CompanionTheory.RgEis.InMTopPf.inMTop
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:18:30.342117+00:00
-- url     : https://prove2.me/theorems/9aa7bced-5ac0-5239-a8aa-440ff28131c4
-- title:
--   In MTop Pf: in MTop
-- statement:
--   The In MTop Pf construction uses the in MTop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfForallInM.lean#L101-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfForallInM.lean#L101-L102

import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_35.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfForallInM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology
open PositivityTheory.RgEis PositivityTheory.RgEis.TF
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEis GlobalTheory.CompanionTheory.RgEis.InMTopPf
variable {k : Type} [Field k] [NumberField k]

theorem GlobalTheory.CompanionTheory.RgEis.InMTopPf.inMTop : InMTop := by sorry
