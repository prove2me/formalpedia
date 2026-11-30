-- Prove2me | Theorems.hex_8c.hex_b0.Thm_P2M_ChowFormHeightComparison__CF_A_isProjPrime_pr_7253d6fe3e66
-- name    : P2M_ChowFormHeightComparison__CF_A_isProjPrime_pr_7253d6fe3e66
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:53:11.362493+00:00
-- url     : https://prove2.me/theorems/8cb05ad4-620c-4e40-bbed-b943cad6b063
-- title:
--   P2 M Chow Form Height Comparison  CF A is Proj Prime pr 7253d6fe3e66: P2 M Chow Form Height Comparison  CF A is Proj Prime pr 7253d6fe3e66
-- statement:
--   The P2 M Chow Form Height Comparison  CF A is Proj Prime pr 7253d6fe3e66 construction uses the P2 M Chow Form Height Comparison  CF A is Proj Prime pr 7253d6fe3e66 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L79-L80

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

theorem P2M_ChowFormHeightComparison__CF_A_isProjPrime_pr_7253d6fe3e66 (hk : t k = 1) (q : Ideal A) [q.IsPrime] : IsProjPrime (pr c t q) := by sorry

alias «ChowFormHeightComparison₂».«CF».«A».«isProjPrime_pr» := P2M_ChowFormHeightComparison__CF_A_isProjPrime_pr_7253d6fe3e66
