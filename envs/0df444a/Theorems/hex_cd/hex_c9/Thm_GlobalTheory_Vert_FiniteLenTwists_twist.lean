-- Prove2me | Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist
-- name    : GlobalTheory.Vert.FiniteLenTwists.twist
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:33:11.105613+00:00
-- url     : https://prove2.me/theorems/cdc9eaa1-0c60-5e37-8dc1-472392e1bb0e
-- title:
--   Finite Len Twists: twist
-- statement:
--   The Finite Len Twists construction uses the twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L219-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L219-L222

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist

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

theorem GlobalTheory.Vert.FiniteLenTwists.twist (h : FiniteLenTwists R F) (hM : M.IsLB) :
    FiniteLenTwists R (twist F M) := by sorry
