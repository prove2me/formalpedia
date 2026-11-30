-- Prove2me | Theorems.hex_bf.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman__fun_add_38c9a93bb370
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman__fun_add_38c9a93bb370
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:42:59.006063+00:00
-- url     : https://prove2.me/theorems/bf3b975a-abc7-5857-8691-0739f9c57c25
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman  fun add 38c9a93bb370: P2 M Ground Theory Heights  Heights Kleiman  fun add 38c9a93bb370
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman  fun add 38c9a93bb370 construction uses the P2 M Ground Theory Heights  Heights Kleiman  fun add 38c9a93bb370 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L83-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L83-L87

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman__fun_add_38c9a93bb370 (K : Chart x) (z z' : ((G.twist (B.pow n)).twist (twistSys S x c)).sub K) :
    ιfun η M₀ n c hG hB K (z + z') = ιfun η M₀ n c hG hB K z + ιfun η M₀ n c hG hB K z' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«ιfun_add» := P2M_GroundTheory_Heights__Heights_Kleiman__fun_add_38c9a93bb370
