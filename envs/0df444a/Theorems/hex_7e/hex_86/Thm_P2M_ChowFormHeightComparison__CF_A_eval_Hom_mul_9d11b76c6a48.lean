-- Prove2me | Theorems.hex_7e.hex_86.Thm_P2M_ChowFormHeightComparison__CF_A_eval_Hom_mul_9d11b76c6a48
-- name    : P2M_ChowFormHeightComparison__CF_A_eval_Hom_mul_9d11b76c6a48
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:53:15.556072+00:00
-- url     : https://prove2.me/theorems/7e868d86-1efd-479b-9f4c-cb34bbaf04d4
-- title:
--   P2 M Chow Form Height Comparison  CF A eval Hom mul 9d11b76c6a48: P2 M Chow Form Height Comparison  CF A eval Hom mul 9d11b76c6a48
-- statement:
--   The P2 M Chow Form Height Comparison  CF A eval Hom mul 9d11b76c6a48 construction uses the P2 M Chow Form Height Comparison  CF A eval Hom mul 9d11b76c6a48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L37-L42

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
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
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)

theorem P2M_ChowFormHeightComparison__CF_A_eval_Hom_mul_9d11b76c6a48 {d : ℕ} {g : MvPolynomial (Fin m) R} (hg : g.IsHomogeneous d) (a : A) :
    eval₂Hom c (fun j => t j * a) g = eval₂Hom c t g * a ^ d := by sorry

alias «ChowFormHeightComparison₂».«CF».«A».«eval₂Hom_mul» := P2M_ChowFormHeightComparison__CF_A_eval_Hom_mul_9d11b76c6a48
