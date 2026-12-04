-- Prove2me | Theorems.hex_99.hex_6f.Thm_GlobalTheory_LastSteps_fnModAt_iff
-- name    : GlobalTheory.LastSteps.fnModAt_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:46:07.087553+00:00
-- url     : https://prove2.me/theorems/996f166b-acad-57b7-aed9-cf838c93341e
-- title:
--   Last Steps: fn Mod At iff
-- statement:
--   The Last Steps construction uses the fn Mod At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemZmuOfPowPred.lean#L179-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemZmuOfPowPred.lean#L179-L183

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {E K : Type} [Field E] [NumberField E] [Field K]
variable {P : HeightOneSpectrum (𝓞 E)} {V W U : Type} [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
  [AddCommGroup U] [Module E U]

theorem GlobalTheory.LastSteps.fnModAt_iff {a b : ℕ} (N : Submodule (𝓞 E) (Sp E a)) (N' : Submodule (𝓞 E) (Sp E b)) (Φ : HomE E a b → K) :
    FnModAt P N N' Φ ↔ Good P (homS (localization₂ P.asIdeal N) (localization₂ P.asIdeal N')) Φ := by sorry
