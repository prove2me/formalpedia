-- Prove2me | Theorems.hex_d4.hex_06.Thm_GlobalTheory_AdjDescent_inner_apply_of_norm
-- name    : GlobalTheory.AdjDescent.inner_apply_of_norm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:10:38.257704+00:00
-- url     : https://prove2.me/theorems/d406935c-9f24-5214-8c4c-4b54e1a064b2
-- title:
--   Adj Descent: inner apply of norm
-- statement:
--   The Adj Descent construction uses the inner apply of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointIntertwinerDiscreteSeriesDescends.lean#L54-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointIntertwinerDiscreteSeriesDescends.lean#L54-L66

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_1c.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointIntertwinerDiscreteSeriesDescends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
open Matrix
open GlobalTheory GlobalTheory.AdjDescent

theorem GlobalTheory.AdjDescent.inner_apply_of_norm {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : G →* (H →L[ℂ] H)) (h : ∀ g x, ‖ρ g x‖ = ‖x‖) (g : G) (x y : H) :
    inner ℂ x (ρ g y) = inner ℂ (ρ g⁻¹ x) y := by sorry
