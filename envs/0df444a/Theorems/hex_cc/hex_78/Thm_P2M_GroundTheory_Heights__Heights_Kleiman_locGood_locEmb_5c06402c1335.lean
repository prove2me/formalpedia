-- Prove2me | Theorems.hex_cc.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_locGood_locEmb_5c06402c1335
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_locGood_locEmb_5c06402c1335
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:58:43.95818+00:00
-- url     : https://prove2.me/theorems/cc780d13-954f-4830-9e67-2753239b92f8
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman loc Good loc Emb 5c06402c1335: P2 M Ground Theory Heights  Heights Kleiman loc Good loc Emb 5c06402c1335
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman loc Good loc Emb 5c06402c1335 construction uses the P2 M Ground Theory Heights  Heights Kleiman loc Good loc Emb 5c06402c1335 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitLoc.lean#L179-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitLoc.lean#L179-L207

import Mathlib
import Definitions.hex_82.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitChart
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Pointwise AddMonoidAlgebra
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {r : ℕ} (η : Fin (r + 1) → Ω)
variable (M₀ : FinGradedSub (S := S) (x := x) Ω)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_locGood_locEmb_5c06402c1335 (I : StdCell N) (hI : I.1 ⊆ support x) {c : ℤ}
    {w : LocMod (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀) I.1} (hw : w ∈ degLoc (twGraded η M₀) c I) :
    LocGood η M₀ c I.1 (UT.toL (locEmb η M₀ I.1 hI w)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«locGood_locEmb» := P2M_GroundTheory_Heights__Heights_Kleiman_locGood_locEmb_5c06402c1335
