-- Prove2me | Theorems.hex_65.hex_86.Thm_GlobalTheory_ParPairArrows_low_bound
-- name    : GlobalTheory.ParPairArrows.low_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:24:52.17141+00:00
-- url     : https://prove2.me/theorems/6586aa23-f706-57e7-b039-656bcf81a7fd
-- title:
--   Par Pair Arrows: low bound
-- statement:
--   The Par Pair Arrows construction uses the low bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientThetaParamsColumnArrows.lean#L28-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientThetaParamsColumnArrows.lean#L28-L51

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

theorem GlobalTheory.ParPairArrows.low_bound (hN : G.NearMid) (hs : 1 ≤ G.s) {j : ℕ} (hj : j ≤ G.m) {x : ℚ}
    (hx : x ∈ G.cloudHalf ∨ ∃ l, G.m - j + 1 ≤ l ∧ l ≤ G.m ∧ x ∈ G.blockC' l) :
    x ≤ G.a (G.m - j) - G.ga / 2 + G.s / 2 := by sorry
