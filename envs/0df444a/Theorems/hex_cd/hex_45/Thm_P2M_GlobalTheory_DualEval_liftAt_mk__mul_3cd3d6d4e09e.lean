-- Prove2me | Theorems.hex_cd.hex_45.Thm_P2M_GlobalTheory_DualEval_liftAt_mk__mul_3cd3d6d4e09e
-- name    : P2M_GlobalTheory_DualEval_liftAt_mk__mul_3cd3d6d4e09e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:03:49.977649+00:00
-- url     : https://prove2.me/theorems/cd457dc3-0182-40e4-a052-90ab187fbda4
-- title:
--   P2 M Global Theory Dual Eval lift At mk  mul 3cd3d6d4e09e: P2 M Global Theory Dual Eval lift At mk  mul 3cd3d6d4e09e
-- statement:
--   The P2 M Global Theory Dual Eval lift At mk  mul 3cd3d6d4e09e construction uses the P2 M Global Theory Dual Eval lift At mk  mul 3cd3d6d4e09e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalRingPointDualNumberSndLinearDerivation.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalRingPointDualNumberSndLinearDerivation.lean#L52-L60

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

theorem P2M_GlobalTheory_DualEval_liftAt_mk__mul_3cd3d6d4e09e (φ : S →+* DualNumber K) (hφ : ∀ s, (φ s).fst = ψ s) (s : S)
    (t : (RingHom.ker ψ).primeCompl) :
    liftAt ψ φ hφ (IsLocalization.mk' (Localization.AtPrime (RingHom.ker ψ)) s t) * φ t = φ s := by sorry

alias «GlobalTheory».«DualEval».«liftAt_mk'_mul» := P2M_GlobalTheory_DualEval_liftAt_mk__mul_3cd3d6d4e09e
