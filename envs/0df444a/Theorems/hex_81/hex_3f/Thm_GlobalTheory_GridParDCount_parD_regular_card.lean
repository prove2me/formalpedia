-- Prove2me | Theorems.hex_81.hex_3f.Thm_GlobalTheory_GridParDCount_parD_regular_card
-- name    : GlobalTheory.GridParDCount.parD_regular_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:02:44.606502+00:00
-- url     : https://prove2.me/theorems/813fc9d5-fefb-5c23-a98e-304b8d59842d
-- title:
--   Grid Par DCount: par D regular card
-- statement:
--   The Grid Par DCount construction uses the par D regular card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridParameterRegularCardEqRankFormula.lean#L92-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridParameterRegularCardEqRankFormula.lean#L92-L96

import Mathlib
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_ba.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridMinimalGapEqChiGridGapGammaOne
import Definitions.hex_b0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridParameterRegularCardEqRankFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Finset
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridParDCount
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ

theorem GlobalTheory.GridParDCount.parD_regular_card : ∀ (D : D7), HostHyp D → ∀ (τ : D.what₂.Tau) (i j : ℕ), 1 ≤ i → i ≤ D.R.m → j ≤ D.R.m →
    GlobalTheory.SignedHC.IsRegular ((GlobalTheory.Grid.grid D τ).parD i j) ∧ ((GlobalTheory.Grid.grid D τ).parD i j).card = GlobalTheory.Grid.rkV D i j := by sorry
