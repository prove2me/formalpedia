-- Prove2me | Theorems.hex_90.hex_b0.Thm_GlobalTheory_CentSep_centraliser_comm_of_separable
-- name    : GlobalTheory.CentSep.centraliser_comm_of_separable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:35.503142+00:00
-- url     : https://prove2.me/theorems/90b0080b-0375-59c9-8a70-29d32b2785c0
-- title:
--   Cent Sep: centraliser comm of separable
-- statement:
--   The Cent Sep construction uses the centraliser comm of separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraicRealisationHolomorphicMap.lean#L86-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraicRealisationHolomorphicMap.lean#L86-L99

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_69.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicRealisationHolomorphicMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
open GlobalTheory GlobalTheory.CentSep

theorem GlobalTheory.CentSep.centraliser_comm_of_separable : ∀ (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (γ g h : GL ι K),
  (γ : Matrix ι ι K).charpoly.Separable → g * γ = γ * g → h * γ = γ * h → g * h = h * g := by sorry
