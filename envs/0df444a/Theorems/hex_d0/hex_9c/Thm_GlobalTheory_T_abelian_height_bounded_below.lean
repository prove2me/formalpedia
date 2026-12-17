-- Prove2me | Theorems.hex_d0.hex_9c.Thm_GlobalTheory_T_abelian_height_bounded_below
-- name    : GlobalTheory.T.abelian_height_bounded_below
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:26:08.958071+00:00
-- url     : https://prove2.me/theorems/d09c655e-94a2-5a45-bd4c-b24c4999a56b
-- title:
--   T: abelian height bounded below
-- statement:
--   The T construction uses the abelian height bounded below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianHeightBoundedBelowStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianHeightBoundedBelowStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f5.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianHeightBoundedBelow
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_56.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianHeightBoundedBelowStatement
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abelian_height_bounded_below : Hypotheses2 → HypothesesH → ∀ (D : D7) (O : Setup D), O.Core → ∀ c : O.s.Comp, ∃ C : ℝ, ∀ b : (O.var c).X, IsClosed ({b} : Set (O.var c).X) → -C ≤ (O.met.ab c).ht b := by sorry
