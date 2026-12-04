-- Prove2me | Theorems.hex_b4.hex_6c.Thm_GlobalTheory_GridParD_gridDataAtRealPlace_neg_firstLowEnd_lt_cloud
-- name    : GlobalTheory.GridParD.gridDataAtRealPlace_neg_firstLowEnd_lt_cloud
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:51:42.773012+00:00
-- url     : https://prove2.me/theorems/b46cef18-709b-5da8-9bb4-f2952a2b6f82
-- title:
--   Grid Par D: grid Data At Real Place neg first Low End lt cloud
-- statement:
--   The Grid Par D construction uses the grid Data At Real Place neg first Low End lt cloud property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDataAtRealPlaceNegFirstLowEndLtCloud.lean#L248-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDataAtRealPlaceNegFirstLowEndLtCloud.lean#L248-L266

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridDataAtRealPlaceNegFirstLowEndLtCloud
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.GridParD
open GlobalTheory.SignedHC Finset
variable (D : D7) (τ : D.what₂.Tau)

theorem GlobalTheory.GridParD.gridDataAtRealPlace_neg_firstLowEnd_lt_cloud : ∀ q, 2 ≤ q → q ≤ (grid D τ).k → -((grid D τ).b 1 : ℚ) < (grid D τ).v q := by sorry
