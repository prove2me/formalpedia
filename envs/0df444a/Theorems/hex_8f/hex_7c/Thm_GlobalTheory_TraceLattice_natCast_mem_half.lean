-- Prove2me | Theorems.hex_8f.hex_7c.Thm_GlobalTheory_TraceLattice_natCast_mem_half
-- name    : GlobalTheory.TraceLattice.natCast_mem_half
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:39:19.037408+00:00
-- url     : https://prove2.me/theorems/8f7c0242-2752-542c-aaaf-ecc9be8c5066
-- title:
--   Trace Lattice: nat Cast mem half
-- statement:
--   The Trace Lattice construction uses the nat Cast mem half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwistTrivialOnRational.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwistTrivialOnRational.lean#L25-L28

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionShortThetaSeriesRootOfUnityMul
import Definitions.hex_9d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelCoverDatumSimilitudeAdjointTransport
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqOfForallAlgClosed
import Definitions.hex_2c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetCharacterReductionInvariant
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational
import Theorems.hex_e9.hex_56.Thm_GlobalTheory_LevelGroupTest_natCast_mem_half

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
open GlobalTheory GlobalTheory.TraceLattice
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.OnTies GlobalTheory.DatumInverseCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}

theorem GlobalTheory.TraceLattice.natCast_mem_half (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) : ((l.M : ℕ) : 𝓞 E) ∈ l.Mb ∧ ((l.M : ℕ) : 𝓞 E) ∈ Mfr l := by sorry
