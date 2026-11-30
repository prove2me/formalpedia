-- Prove2me | Theorems.hex_c6.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_cf_locResS_065546844c95
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_cf_locResS_065546844c95
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:43:08.609154+00:00
-- url     : https://prove2.me/theorems/c64cd60f-ffe4-53e4-a0bf-de0e262a9969
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman cf loc Res S 065546844c95: P2 M Ground Theory Heights  Heights Kleiman cf loc Res S 065546844c95
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman cf loc Res S 065546844c95 construction uses the P2 M Ground Theory Heights  Heights Kleiman cf loc Res S 065546844c95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L54-L58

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_cf_locResS_065546844c95 (I J : StdCell N) (hI : I.1 ⊆ support x) (hJ : J.1 ⊆ support x) (h : I.1 ⊆ J.1)
    (w : LocMod (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀) I.1) :
    cf η M₀ n c J.1 hJ (locResS I J h w) = cf η M₀ n c I.1 hI w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«cf_locResS» := P2M_GroundTheory_Heights__Heights_Kleiman_cf_locResS_065546844c95
