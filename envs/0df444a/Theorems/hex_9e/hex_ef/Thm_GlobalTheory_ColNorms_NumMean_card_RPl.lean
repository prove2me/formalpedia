-- Prove2me | Theorems.hex_9e.hex_ef.Thm_GlobalTheory_ColNorms_NumMean_card_RPl
-- name    : GlobalTheory.ColNorms.NumMean.card_RPl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:02:02.728155+00:00
-- url     : https://prove2.me/theorems/9eef0cd7-c258-500f-a669-66b20c95a371
-- title:
--   Num Mean: card RPl
-- statement:
--   The Num Mean construction uses the card RPl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ErrorUnitExponentialEstimate.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ErrorUnitExponentialEstimate.lean#L36-L38

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_1a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ErrorUnitExponentialEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.NumMean
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms

theorem GlobalTheory.ColNorms.NumMean.card_RPl (R : Ranks) : (Fintype.card (RPl R) : ℝ) = R.f := by sorry
