-- Prove2me | Theorems.hex_cc.hex_ad.Thm_GlobalTheory_MatUnitIso_phiL_one
-- name    : GlobalTheory.MatUnitIso.phiL_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:25:01.942737+00:00
-- url     : https://prove2.me/theorems/ccad3746-a726-535c-81d2-45f6ee6918b7
-- title:
--   Mat Unit Iso: phi L one
-- statement:
--   The Mat Unit Iso construction uses the phi L one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryHaarBallLowerBound.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryHaarBallLowerBound.lean#L54-L56

import Mathlib
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntVZero
import Definitions.hex_39.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHom
import Definitions.hex_63.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryHaarBallLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.MatUnitIso
variable {k K B : Type} [Field k] [CommRing K] [Ring B] [Algebra k K] [Algebra k B]

theorem GlobalTheory.MatUnitIso.phiL_one {n : ℕ} (ι : K →ₐ[k] B) (E : Fin n → Fin n → B)
    (h1 : ∑ a, E a a = 1) : phiL ι E 1 = 1 := by sorry
