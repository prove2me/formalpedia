-- Prove2me | Theorems.hex_c9.hex_d4.Thm_GlobalTheory_CoordP_embInd
-- name    : GlobalTheory.CoordP.embInd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:09:26.498844+00:00
-- url     : https://prove2.me/theorems/c9d44eeb-c2cc-5a51-80ca-feccf0447f61
-- title:
--   Coord P: emb Ind
-- statement:
--   The Coord P construction uses the emb Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogIdealMulSpanMap.lean#L82-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogIdealMulSpanMap.lean#L82-L122

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_da.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogIdealMulSpanMap
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.CoordP
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.CoordP.embInd (G : HTGroup p) {ι : Type} [Fintype ι] (f : Module.Basis ι ℚ G.F) (a : ι → ℚ_[p])
    (h1 : ∀ w, ∑ k, a k • G.emb w (f k) = 0)
    (h2 : ∀ w, ∑ k, a k • G.emb w (IsCMField.complexConj G.F (f k)) = 0) : a = 0 := by sorry
