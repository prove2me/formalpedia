-- Prove2me | Theorems.hex_bd.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Gm_d_99c186f14370
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_Gm_d_99c186f14370
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:51:04.121906+00:00
-- url     : https://prove2.me/theorems/bd0f6101-9ce9-5d82-adc3-f0ffb2f7c980
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Gm d 99c186f14370: P2 M Ground Theory Heights  Heights Kleiman Gm d 99c186f14370
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Gm d 99c186f14370 construction uses the P2 M Ground Theory Heights  Heights Kleiman Gm d 99c186f14370 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L227-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L227-L236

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_Gm_d_99c186f14370 (i : ℕ) (s : Cech.Cochain (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) i)
    (hs : s ∈ Cech.Cdeg (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) (degLoc (twGraded η M₀) c) i)
    (hs' : Cech.d _ locResS i s ∈
      Cech.Cdeg (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) (degLoc (twGraded η M₀) c) (i + 1)) :
    Gm η M₀ n c hG hB (i + 1) (Cech.d _ locResS i s) hs' =
      Cech.d _ ((G.twist (B.pow n)).twist (twistSys S x c)).res i (Gm η M₀ n c hG hB i s hs) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«Gm_d» := P2M_GroundTheory_Heights__Heights_Kleiman_Gm_d_99c186f14370
