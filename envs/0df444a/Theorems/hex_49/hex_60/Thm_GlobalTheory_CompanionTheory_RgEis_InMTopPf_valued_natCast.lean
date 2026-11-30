-- Prove2me | Theorems.hex_49.hex_60.Thm_GlobalTheory_CompanionTheory_RgEis_InMTopPf_valued_natCast
-- name    : GlobalTheory.CompanionTheory.RgEis.InMTopPf.valued_natCast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:01:42.019201+00:00
-- url     : https://prove2.me/theorems/4960d9d4-8d2f-50be-8f02-580e3844bb67
-- title:
--   In MTop Pf: valued nat Cast
-- statement:
--   The In MTop Pf construction uses the valued nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfForallInM.lean#L70-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfForallInM.lean#L70-L76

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

theorem GlobalTheory.CompanionTheory.RgEis.InMTopPf.valued_natCast (v : HeightOneSpectrum (𝓞 k)) (n : ℕ) :
    Valued.v (n : v.adicCompletion k) = v.intValuation (n : 𝓞 k) := by sorry
