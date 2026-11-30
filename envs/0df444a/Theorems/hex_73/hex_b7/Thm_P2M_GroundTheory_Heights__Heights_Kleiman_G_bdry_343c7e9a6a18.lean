-- Prove2me | Theorems.hex_73.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_G_bdry_343c7e9a6a18
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_G_bdry_343c7e9a6a18
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:44:46.205195+00:00
-- url     : https://prove2.me/theorems/73b7cf36-7cd3-4474-b43d-319188facf4d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman G bdry 343c7e9a6a18: P2 M Ground Theory Heights  Heights Kleiman G bdry 343c7e9a6a18
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman G bdry 343c7e9a6a18 construction uses the P2 M Ground Theory Heights  Heights Kleiman G bdry 343c7e9a6a18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L257-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L257-L275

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_G_bdry_343c7e9a6a18 (i : ℕ) (s : Cech.Cochain (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) i)
    (hs : s ∈ Cech.Cdeg (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) (degLoc (twGraded η M₀) c) i)
    (hb : s ∈ Cech.bdryDeg (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀))
      (degLoc (twGraded η M₀) c) locResS i) :
    Gm η M₀ n c hG hB i s hs ∈ Cech.bdry (fun K : Chart x => ↥(((G.twist (B.pow n)).twist (twistSys S x c)).sub K))
      ((G.twist (B.pow n)).twist (twistSys S x c)).res i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«G_bdry» := P2M_GroundTheory_Heights__Heights_Kleiman_G_bdry_343c7e9a6a18
