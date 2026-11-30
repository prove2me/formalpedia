-- Prove2me | Theorems.hex_6f.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_locLen_quot_prime_eq_zero
-- name    : ReciprocityTheory.ChartRestriction.G.AI.I1.locLen_quot_prime_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:38.990273+00:00
-- url     : https://prove2.me/theorems/6f655851-db06-5254-9de9-c2bce376fd38
-- title:
--   I1: loc Len quot prime eq zero
-- statement:
--   The I1 construction uses the loc Len quot prime eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/CurveFilt.lean#L345-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/CurveFilt.lean#L345-L361

import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_80.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
variable {R : Type*} [CommRing R]

theorem ReciprocityTheory.ChartRestriction.G.AI.I1.locLen_quot_prime_eq_zero {P : Ideal R} (p : PrimeSpectrum R) {s : R} (hsP : s ∈ P)
    (hs : s ∉ p.asIdeal) : locLen (R ⧸ P) p = 0 := by sorry
