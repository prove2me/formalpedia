-- Prove2me | Theorems.hex_74.hex_6b.Thm_GlobalTheory_ShFam_Pad_AdmTest_letterOf_inl
-- name    : GlobalTheory.ShFam.Pad.AdmTest.letterOf_inl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:42:40.781527+00:00
-- url     : https://prove2.me/theorems/746b0461-1734-5371-88fe-7789e72c3c3c
-- title:
--   Adm Test: letter Of inl
-- statement:
--   The Adm Test construction uses the letter Of inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FiniteTwistingNotIsGenerator.lean#L112-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FiniteTwistingNotIsGenerator.lean#L112-L113

import Mathlib
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationLtOneOfInvNotMem
import Definitions.hex_e3.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteTwistingNotIsGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.AdmTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.ShFam.Pad.AdmTest.letterOf_inl (x : Letter Dw) : letterOf Dw (.inl (x.1, x.2)) = some x := by sorry
