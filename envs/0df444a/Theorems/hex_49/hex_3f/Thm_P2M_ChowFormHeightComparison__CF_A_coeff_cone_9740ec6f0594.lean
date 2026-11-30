-- Prove2me | Theorems.hex_49.hex_3f.Thm_P2M_ChowFormHeightComparison__CF_A_coeff_cone_9740ec6f0594
-- name    : P2M_ChowFormHeightComparison__CF_A_coeff_cone_9740ec6f0594
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:39:56.327662+00:00
-- url     : https://prove2.me/theorems/493f3458-4396-5c85-bf0e-a502071402b2
-- title:
--   P2 M Chow Form Height Comparison  CF A coeff cone 9740ec6f0594: P2 M Chow Form Height Comparison  CF A coeff cone 9740ec6f0594
-- statement:
--   The P2 M Chow Form Height Comparison  CF A coeff cone 9740ec6f0594 construction uses the P2 M Chow Form Height Comparison  CF A coeff cone 9740ec6f0594 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L27-L35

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

theorem P2M_ChowFormHeightComparison__CF_A_coeff_cone_9740ec6f0594 (g : MvPolynomial (Fin m) R) (d : ℕ) :
    (cone c t g).coeff d = eval₂Hom c t (homogeneousComponent d g) := by sorry

alias «ChowFormHeightComparison₂».«CF».«A».«coeff_cone» := P2M_ChowFormHeightComparison__CF_A_coeff_cone_9740ec6f0594
