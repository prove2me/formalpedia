-- Prove2me | Theorems.hex_ac.hex_71.Thm_GlobalTheory_Vert_finiteLenTwists_of_support
-- name    : GlobalTheory.Vert.finiteLenTwists_of_support
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:33:07.690535+00:00
-- url     : https://prove2.me/theorems/ac71c89b-5819-55a7-80cc-52daf9e6379f
-- title:
--   Vert: finite Len Twists of support
-- statement:
--   The Vert construction uses the finite Len Twists of support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L286-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L286-L307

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

theorem GlobalTheory.Vert.finiteLenTwists_of_support [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    {f : X ⟶ Sp R} (hf : ∀ r, algebraMap R Γ(X, ⊤) r = f.appTop ((Scheme.ΓSpecIso (.of R)).inv r))
    (hp : IsProjOver f) [IsFiniteQC F] {n : ℕ} (hn : suppDim F < n) {a : R} (ha : a ≠ 0)
    (h : ∀ x ∈ support F, x ∉ X.basicOpen (algebraMap R Γ(X, ⊤) a)) : FiniteLenTwists R F := by sorry
