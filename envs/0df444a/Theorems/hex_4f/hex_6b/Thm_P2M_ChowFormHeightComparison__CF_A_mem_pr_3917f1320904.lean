-- Prove2me | Theorems.hex_4f.hex_6b.Thm_P2M_ChowFormHeightComparison__CF_A_mem_pr_3917f1320904
-- name    : P2M_ChowFormHeightComparison__CF_A_mem_pr_3917f1320904
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:50:51.319777+00:00
-- url     : https://prove2.me/theorems/4f6bb79b-4656-4b4f-a800-0ab45e5f91bd
-- title:
--   P2 M Chow Form Height Comparison  CF A mem pr 3917f1320904: P2 M Chow Form Height Comparison  CF A mem pr 3917f1320904
-- statement:
--   The P2 M Chow Form Height Comparison  CF A mem pr 3917f1320904 construction uses the P2 M Chow Form Height Comparison  CF A mem pr 3917f1320904 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L48-L50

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
variable {c t}

theorem P2M_ChowFormHeightComparison__CF_A_mem_pr_3917f1320904 {q : Ideal A} {g : MvPolynomial (Fin m) R} :
    g ∈ pr c t q ↔ ∀ d, eval₂Hom c t (homogeneousComponent d g) ∈ q := by sorry

alias «ChowFormHeightComparison₂».«CF».«A».«mem_pr» := P2M_ChowFormHeightComparison__CF_A_mem_pr_3917f1320904
