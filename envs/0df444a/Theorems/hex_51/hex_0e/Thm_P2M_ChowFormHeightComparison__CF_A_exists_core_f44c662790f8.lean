-- Prove2me | Theorems.hex_51.hex_0e.Thm_P2M_ChowFormHeightComparison__CF_A_exists_core_f44c662790f8
-- name    : P2M_ChowFormHeightComparison__CF_A_exists_core_f44c662790f8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:55:24.445385+00:00
-- url     : https://prove2.me/theorems/510e2391-da8c-423a-9d72-23b312c4ffa8
-- title:
--   P2 M Chow Form Height Comparison  CF A exists core f44c662790f8: P2 M Chow Form Height Comparison  CF A exists core f44c662790f8
-- statement:
--   The P2 M Chow Form Height Comparison  CF A exists core f44c662790f8 construction uses the P2 M Chow Form Height Comparison  CF A exists core f44c662790f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L135-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L135-L149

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
variable {k : Fin m}

theorem P2M_ChowFormHeightComparison__CF_A_exists_core_f44c662790f8 (W : Ideal (MvPolynomial (Fin m) R)) [W.IsPrime] :
    ∃ W' : Ideal (MvPolynomial (Fin m) R), W'.IsPrime ∧ IsHomogIdeal W' ∧ W' ≤ W ∧
      ∀ g, (∀ d, homogeneousComponent d g ∈ W) → g ∈ W' := by sorry

alias «ChowFormHeightComparison₂».«CF».«A».«exists_core» := P2M_ChowFormHeightComparison__CF_A_exists_core_f44c662790f8
