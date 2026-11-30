-- Prove2me | Theorems.hex_4f.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_gm_d_b4200cc9ac24
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_gm_d_b4200cc9ac24
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:43:13.240315+00:00
-- url     : https://prove2.me/theorems/4f9c918d-6e58-42c4-bd0b-60bb599c2f45
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman gm d b4200cc9ac24: P2 M Ground Theory Heights  Heights Kleiman gm d b4200cc9ac24
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman gm d b4200cc9ac24 construction uses the P2 M Ground Theory Heights  Heights Kleiman gm d b4200cc9ac24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L201-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L201-L207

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_gm_d_b4200cc9ac24 (i : ℕ) (s : Cech.Cochain (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) i)
    (K : Cech.Idx (support x) (i + 1)) :
    gm η M₀ n c (i + 1) (Cech.d _ locResS i s) K = ∑ j : K.1.1, Cech.sgn K.1.1 j • gm η M₀ n c i s (Cech.face K j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«gm_d» := P2M_GroundTheory_Heights__Heights_Kleiman_gm_d_b4200cc9ac24
