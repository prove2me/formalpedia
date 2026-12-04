-- Prove2me | Theorems.hex_d6.hex_53.Thm_GlobalTheory_Vert_exists_smulHom_pow_eq_zero
-- name    : GlobalTheory.Vert.exists_smulHom_pow_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:33:10.701494+00:00
-- url     : https://prove2.me/theorems/d653f124-d66b-5519-ad60-868c600846fc
-- title:
--   Vert: exists smul Hom pow eq zero
-- statement:
--   The Vert construction uses the exists smul Hom pow eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L271-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L271-L284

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
variable {F G : X.Modules} {M N : LB X} {S : ShortComplex X.Modules}
variable {R}

theorem GlobalTheory.Vert.exists_smulHom_pow_eq_zero [CompactSpace X] [IsFiniteQC F] (a : Γ(X, ⊤))
    (h : ∀ x ∈ support F, x ∉ X.basicOpen a) : ∃ m : ℕ, smulHom F (a ^ m) = 0 := by sorry
