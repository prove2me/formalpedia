-- Prove2me | Theorems.hex_d5.hex_9c.Thm_GlobalTheory_Vert_chiLenPic_shortExact
-- name    : GlobalTheory.Vert.chiLenPic_shortExact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:33:17.134029+00:00
-- url     : https://prove2.me/theorems/d59cefe0-ba83-5824-b43e-61e5bcbd6ec1
-- title:
--   Vert: chi Len Pic short Exact
-- statement:
--   The Vert construction uses the chi Len Pic short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L228-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L228-L234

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

theorem GlobalTheory.Vert.chiLenPic_shortExact (hS : S.ShortExact) (h₁ : FiniteLenTwists R S.X₁)
    (h₃ : FiniteLenTwists R S.X₃) :
    chiLenPic R S.X₂ = chiLenPic R S.X₁ + chiLenPic R S.X₃ := by sorry
