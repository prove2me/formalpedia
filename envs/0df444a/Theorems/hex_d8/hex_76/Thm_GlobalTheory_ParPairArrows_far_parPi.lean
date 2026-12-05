-- Prove2me | Theorems.hex_d8.hex_76.Thm_GlobalTheory_ParPairArrows_far_parPi
-- name    : GlobalTheory.ParPairArrows.far_parPi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:17:51.562473+00:00
-- url     : https://prove2.me/theorems/d8768535-62fe-5bbe-a549-e1554bfaef0e
-- title:
--   Par Pair Arrows: far par Pi
-- statement:
--   The Par Pair Arrows construction uses the far par Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientThetaParamsColumnArrows.lean#L116-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientThetaParamsColumnArrows.lean#L116-L132

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_7c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsColumnArrows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.ParPairArrows
open GlobalTheory.SignedHC Finset
variable (G : GridData)

theorem GlobalTheory.ParPairArrows.far_parPi (hN : G.NearMid) (hs : 1 ≤ G.s) (hγ : (G.s : ℚ) + 4 ≤ G.ga) {i : ℕ} (hi : i < G.m) :
    FarFrom (G.cen (G.m - i) : ℚ) (((G.s : ℚ) + 2) / 2) (G.parPi i) := by sorry
