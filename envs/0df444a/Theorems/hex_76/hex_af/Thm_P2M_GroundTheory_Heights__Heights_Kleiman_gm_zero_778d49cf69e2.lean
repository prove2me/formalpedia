-- Prove2me | Theorems.hex_76.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_gm_zero_778d49cf69e2
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_gm_zero_778d49cf69e2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:52:14.532202+00:00
-- url     : https://prove2.me/theorems/76af3c32-62b3-463f-b454-08f4ee05013d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman gm zero 778d49cf69e2: P2 M Ground Theory Heights  Heights Kleiman gm zero 778d49cf69e2
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman gm zero 778d49cf69e2 construction uses the P2 M Ground Theory Heights  Heights Kleiman gm zero 778d49cf69e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L198-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L198-L199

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_gm_zero_778d49cf69e2 (i : ℕ) (K : Cech.Idx (support x) i) : gm η M₀ n c i 0 K = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«gm_zero» := P2M_GroundTheory_Heights__Heights_Kleiman_gm_zero_778d49cf69e2
