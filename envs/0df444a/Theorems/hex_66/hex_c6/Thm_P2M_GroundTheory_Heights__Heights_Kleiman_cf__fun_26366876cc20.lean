-- Prove2me | Theorems.hex_66.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_cf__fun_26366876cc20
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_cf__fun_26366876cc20
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:43:45.298992+00:00
-- url     : https://prove2.me/theorems/66c67983-2d8c-4ed9-83cc-ff57c8682c7f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman cf  fun 26366876cc20: P2 M Ground Theory Heights  Heights Kleiman cf  fun 26366876cc20
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman cf  fun 26366876cc20 construction uses the P2 M Ground Theory Heights  Heights Kleiman cf  fun 26366876cc20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L94-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L94-L97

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_cf__fun_26366876cc20 (K : Chart x) (z : ((G.twist (B.pow n)).twist (twistSys S x c)).sub K) :
    cf η M₀ n c K.1 K.2.2 (ιfun η M₀ n c hG hB K z) = z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«cf_ιfun» := P2M_GroundTheory_Heights__Heights_Kleiman_cf__fun_26366876cc20
