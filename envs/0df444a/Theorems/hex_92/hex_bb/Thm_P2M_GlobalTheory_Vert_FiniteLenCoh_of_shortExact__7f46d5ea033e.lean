-- Prove2me | Theorems.hex_92.hex_bb.Thm_P2M_GlobalTheory_Vert_FiniteLenCoh_of_shortExact__7f46d5ea033e
-- name    : P2M_GlobalTheory_Vert_FiniteLenCoh_of_shortExact__7f46d5ea033e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:33:28.501623+00:00
-- url     : https://prove2.me/theorems/92bb461b-d55b-5ea8-8a8e-7247663d310c
-- title:
--   P2 M Global Theory Vert Finite Len Coh of short Exact  7f46d5ea033e: P2 M Global Theory Vert Finite Len Coh of short Exact  7f46d5ea033e
-- statement:
--   The P2 M Global Theory Vert Finite Len Coh of short Exact  7f46d5ea033e construction uses the P2 M Global Theory Vert Finite Len Coh of short Exact  7f46d5ea033e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L106-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L106-L112

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_75.hex_72.Thm_P2M_GlobalTheory_CechAcyclicMod_of_shortExact__4c4247d18efb
import Theorems.hex_a4.hex_fc.Thm_P2M_GlobalTheory_FiniteCohTwists_of_shortExact__0a08babb436d
import Theorems.hex_62.hex_28.Thm_P2M_GlobalTheory_FiniteCoh_of_shortExact__42012e889211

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
variable {R}
open GlobalTheory.Vert.FiniteLenCoh

theorem P2M_GlobalTheory_Vert_FiniteLenCoh_of_shortExact__7f46d5ea033e (hS : S.ShortExact) (h₁ : FiniteLenCoh R S.X₁) (h₂ : FiniteLenCoh R S.X₂) :
    FiniteLenCoh R S.X₃ := by sorry

alias «GlobalTheory».«Vert».«FiniteLenCoh».«of_shortExact₃» := P2M_GlobalTheory_Vert_FiniteLenCoh_of_shortExact__7f46d5ea033e
