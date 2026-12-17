-- Prove2me | Theorems.hex_67.hex_c9.Thm_GlobalTheory_DenseBoundedHeight_ample_bounded
-- name    : GlobalTheory.DenseBoundedHeight.ample_bounded
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:28:57.708006+00:00
-- url     : https://prove2.me/theorems/67c97491-376d-5924-91aa-5ef3b6bb6a7a
-- title:
--   Dense Bounded Height: ample bounded
-- statement:
--   The Dense Bounded Height construction uses the ample bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleBounded.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleBounded.lean#L18-L26

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedOfIsAlgPt
import Definitions.hex_56.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianHeightBoundedBelowStatement
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseClosedPointsBoundedHeightStatement
import Definitions.hex_d0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootHeightLeAbelianHeightStatement
import Definitions.hex_8a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleBounded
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
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.DenseBoundedHeight

theorem GlobalTheory.DenseBoundedHeight.ample_bounded : Hypotheses2 → HypothesesH → ∀ (D : D7) (O : Setup D), O.Core → ∀ c : O.s.Comp, ∃ S : Set (O.var c).X, (∀ b ∈ S, IsClosed ({b} : Set (O.var c).X)) ∧ Dense S ∧ ∃ C : ℝ, ∀ b ∈ S, |(O.met.ab c).ht b| ≤ C := by sorry
