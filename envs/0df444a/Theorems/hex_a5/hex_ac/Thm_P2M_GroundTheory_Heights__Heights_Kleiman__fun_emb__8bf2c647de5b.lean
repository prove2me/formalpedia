-- Prove2me | Theorems.hex_a5.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Kleiman__fun_emb__8bf2c647de5b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman__fun_emb__8bf2c647de5b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:43:43.145986+00:00
-- url     : https://prove2.me/theorems/a5ace9c6-7fa7-468d-91aa-555fc8ff398b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman  fun emb  8bf2c647de5b: P2 M Ground Theory Heights  Heights Kleiman  fun emb  8bf2c647de5b
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman  fun emb  8bf2c647de5b construction uses the P2 M Ground Theory Heights  Heights Kleiman  fun emb  8bf2c647de5b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L110-L113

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
variable {G B : SubSystem S x Ω} (hG : ∀ I, M₀.tilde 0 I = G.sub I)
  (hB : ∀ I, Submodule.span (chartRing S x I) (Set.range η) = B.sub I)

theorem P2M_GroundTheory_Heights__Heights_Kleiman__fun_emb__8bf2c647de5b {i : ℕ} (J : Cech.Idx (Finset.univ : Finset (Fin (N + 1))) i) (h : J.1.1 ⊆ support x)
    (z : ((G.twist (B.pow n)).twist (twistSys S x c)).sub (downI J h).1) :
    UT.toL (locEmb η M₀ J.1.1 h (ιfun η M₀ n c hG hB (downI J h).1 z)) = single ((n : ℤ), c) (z : Ω) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«ιfun_emb'» := P2M_GroundTheory_Heights__Heights_Kleiman__fun_emb__8bf2c647de5b
