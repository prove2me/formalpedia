-- Prove2me | Theorems.hex_78.hex_f5.Thm_P2M_GlobalTheory_DualEval_liftAt_mk__snd_0b9e81a2aa16
-- name    : P2M_GlobalTheory_DualEval_liftAt_mk__snd_0b9e81a2aa16
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:28:42.110004+00:00
-- url     : https://prove2.me/theorems/78f50395-de83-5352-b1b7-102759fb870d
-- title:
--   P2 M Global Theory Dual Eval lift At mk  snd 0b9e81a2aa16: P2 M Global Theory Dual Eval lift At mk  snd 0b9e81a2aa16
-- statement:
--   The P2 M Global Theory Dual Eval lift At mk  snd 0b9e81a2aa16 construction uses the P2 M Global Theory Dual Eval lift At mk  snd 0b9e81a2aa16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalRingPointDualNumberSndLinearDerivation.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalRingPointDualNumberSndLinearDerivation.lean#L65-L71

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_1e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalRingPointDualNumberSndLinearDerivation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TangentOrigin
noncomputable section
open GlobalTheory GlobalTheory.DualEval
attribute [local instance] RingHom.ker_isPrime
variable {S K : Type} [CommRing S] [Field K] (ψ : S →+* K)

theorem P2M_GlobalTheory_DualEval_liftAt_mk__snd_0b9e81a2aa16 (φ : S →+* DualNumber K) (hφ : ∀ s, (φ s).fst = ψ s) (s : S)
    (t : (RingHom.ker ψ).primeCompl) :
    (liftAt ψ φ hφ (IsLocalization.mk' (Localization.AtPrime (RingHom.ker ψ)) s t)).snd =
      ((φ s).snd - ψ s / ψ t * (φ t).snd) / ψ t := by sorry

alias «GlobalTheory».«DualEval».«liftAt_mk'_snd» := P2M_GlobalTheory_DualEval_liftAt_mk__snd_0b9e81a2aa16
