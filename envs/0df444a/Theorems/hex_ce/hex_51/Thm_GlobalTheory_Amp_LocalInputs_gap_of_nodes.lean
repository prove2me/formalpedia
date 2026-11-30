-- Prove2me | Theorems.hex_ce.hex_51.Thm_GlobalTheory_Amp_LocalInputs_gap_of_nodes
-- name    : GlobalTheory.Amp.LocalInputs.gap_of_nodes
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:19:06.173637+00:00
-- url     : https://prove2.me/theorems/ce513e46-3654-55f9-ab8a-5acb62fd39cd
-- title:
--   Local Inputs: gap of nodes
-- statement:
--   The Local Inputs construction uses the gap of nodes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocInOfUniqOfDecLow.lean#L119-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocInOfUniqOfDecLow.lean#L119-L167

import Mathlib
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_6f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOneOfUniq
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OpnFrobCompare
import Definitions.hex_df.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocInOfUniqOfDecLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LocalInputs

theorem GlobalTheory.Amp.LocalInputs.gap_of_nodes (D : D7) (τ : D.what₂.Tau) (h : ℝ) (hanti : StrictAnti (lamD D τ))
    (hb : ∀ j, 1 ≤ j → j + 1 ≤ D.R.m → h ≤ bOne D τ (j + 1) - bOne D τ j) :
    GapAtLeast (epsSH D.R) (lamD D τ) h := by sorry
