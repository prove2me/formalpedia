-- Prove2me | Theorems.hex_66.hex_ba.Thm_GlobalTheory_Vert_chiLen_eq_sum_range
-- name    : GlobalTheory.Vert.chiLen_eq_sum_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:33:07.748961+00:00
-- url     : https://prove2.me/theorems/66ba23e9-c4db-5db2-9673-a7d943f31c84
-- title:
--   Vert: chi Len eq sum range
-- statement:
--   The Vert construction uses the chi Len eq sum range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L61-L66

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Vert
variable {X Y : Scheme.{0}} (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)]
variable {F G : X.Modules} {S : ShortComplex X.Modules}

theorem GlobalTheory.Vert.chiLen_eq_sum_range (N : ℕ) (hN : ∀ n, N ≤ n → Subsingleton (coh F n)) :
    chiLen R F = ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * (Module.length R (coh F n)).toNat := by sorry
