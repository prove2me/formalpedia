-- Prove2me | Theorems.hex_b1.hex_55.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_gm_Fmap_9d58a2e12f36
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_gm_Fmap_9d58a2e12f36
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:43:15.050005+00:00
-- url     : https://prove2.me/theorems/b1554ade-2a44-5e0c-a5e5-71c8d8dab036
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman gm Fmap 9d58a2e12f36: P2 M Ground Theory Heights  Heights Kleiman gm Fmap 9d58a2e12f36
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman gm Fmap 9d58a2e12f36 construction uses the P2 M Ground Theory Heights  Heights Kleiman gm Fmap 9d58a2e12f36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L209-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L209-L212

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_gm_Fmap_9d58a2e12f36 (i : ℕ) (t : Cech.Cochain (fun K : Chart x => ↥(((G.twist (B.pow n)).twist (twistSys S x c)).sub K)) i)
    (K : Cech.Idx (support x) i) : gm η M₀ n c i (Fmap η M₀ n c hG hB i t) K = t K := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«gm_Fmap» := P2M_GroundTheory_Heights__Heights_Kleiman_gm_Fmap_9d58a2e12f36
