-- Prove2me | Theorems.hex_b0.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_locEmb_locResS_d18b3ac72d00
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_locEmb_locResS_d18b3ac72d00
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:43:25.908665+00:00
-- url     : https://prove2.me/theorems/b0fc113d-4106-5066-ba14-46d270d31230
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman loc Emb loc Res S d18b3ac72d00: P2 M Ground Theory Heights  Heights Kleiman loc Emb loc Res S d18b3ac72d00
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman loc Emb loc Res S d18b3ac72d00 construction uses the P2 M Ground Theory Heights  Heights Kleiman loc Emb loc Res S d18b3ac72d00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L60-L63

import Mathlib
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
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
  {x : Fin (N + 1) → Ω} {r : ℕ}
variable (η : Fin (r + 1) → Ω) (M₀ : FinGradedSub (S := S) (x := x) Ω) (n : ℕ) (c : ℤ)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_locEmb_locResS_d18b3ac72d00 (I J : StdCell N) (hI : I.1 ⊆ support x) (hJ : J.1 ⊆ support x) (h : I.1 ⊆ J.1)
    (w : LocMod (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀) I.1) :
    locEmb η M₀ J.1 hJ (locResS I J h w) = locEmb η M₀ I.1 hI w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«locEmb_locResS» := P2M_GroundTheory_Heights__Heights_Kleiman_locEmb_locResS_d18b3ac72d00
