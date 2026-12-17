-- Prove2me | Theorems.hex_64.hex_e6.Thm_GlobalTheory_T_root_height_le_abelian_height
-- name    : GlobalTheory.T.root_height_le_abelian_height
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:32:37.22152+00:00
-- url     : https://prove2.me/theorems/64e6fec8-4d93-5d8a-aac9-8a19d4322211
-- title:
--   T: root height le abelian height
-- statement:
--   The T construction uses the root height le abelian height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootHeightLeAbelianHeightStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootHeightLeAbelianHeightStatement.lean#L9-L10

import Mathlib
import Definitions.hex_7f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootHeightLeAbelianHeight
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootHeightLeAbelianHeightStatement
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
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

theorem GlobalTheory.T.root_height_le_abelian_height : Hypotheses2 → HypothesesH → ∀ (D : D7) (O : Setup D), O.Core → (∀ (P : Finset ℕ) (c : O.s.Comp), O.LatModel P c) → ∀ (c : O.s.Comp) (x : DV.Rt D.what₂.Tau O.N), ∃ C : ℝ, ∀ b : (O.var c).X, IsClosed ({b} : Set (O.var c).X) → |(O.root0 c ∅ x).ht b| ≤ C * (|(O.met.ab c).ht b| + 1) := by sorry
