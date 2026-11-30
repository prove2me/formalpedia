-- Prove2me | Theorems.hex_98.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_pos_5851278e9d9c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_pos_5851278e9d9c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:49:20.224429+00:00
-- url     : https://prove2.me/theorems/98665652-d7f5-5b45-8015-feacac9f738c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Fmap pos 5851278e9d9c: P2 M Ground Theory Heights  Heights Kleiman Fmap pos 5851278e9d9c
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Fmap pos 5851278e9d9c construction uses the P2 M Ground Theory Heights  Heights Kleiman Fmap pos 5851278e9d9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L121-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L121-L124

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_pos_5851278e9d9c (i : ℕ) (t : Cech.Cochain (fun K : Chart x => ↥(((G.twist (B.pow n)).twist (twistSys S x c)).sub K)) i)
    (J : Cech.Idx (Finset.univ : Finset (Fin (N + 1))) i) (h : J.1.1 ⊆ support x) :
    Fmap η M₀ n c hG hB i t J = ιfun η M₀ n c hG hB (downI J h).1 (t (downI J h)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«Fmap_pos» := P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_pos_5851278e9d9c
