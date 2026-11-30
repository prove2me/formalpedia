-- Prove2me | Theorems.hex_d3.hex_5a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_coreT
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.coreT
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:21:54.06914+00:00
-- url     : https://prove2.me/theorems/d35a430e-59bc-5258-b969-419c5aba75cc
-- title:
--   Pf: core T
-- statement:
--   The Pf construction uses the core T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/StabilizerCount.lean#L254-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/StabilizerCount.lean#L254-L358

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.coreT (D : Formalism.BasicNotions.D7) (G : GAtP p) {T : Type} [DecidableEq T] [Nonempty T] (vOf : T → Fin G.P.nV)
    (VVp : Finset T) (e m Dd cStar : ℕ) (tN SN : T → ℕ) (kap : T → ℝ) (Vr : Submodule G.O G.Fn)
    (hs1 : G.Mna.map (((p : G.O) ^ e) • LinearMap.id) ≤ G.M) (hs2 : G.M ≤ G.Mna)
    (h9 : Formalism.MainNotions.SelectionLemmas.Conclusion1 D G) (h12a : ∀ v, ∀ F ∈ G.Mna, G.yv v F ∈ G.Mna)
    (h12b : ∀ v, ∀ F ∈ G.M, G.yv v F ∈ G.M) (h13 : G.FinClasses)
    (hm : 1 ≤ m) (hinj : Set.InjOn vOf (VVp : Set T))
    (hLP : ∀ t0 ∈ VVp, LPprime (W := G.P.W (vOf t0)) (Qq := G.P.Qq (vOf t0)) (O := G.O) (Kf := G.Kf) p
      (G.P.n' (vOf t0)) (G.P.ι (vOf t0)) (G.P.σ (vOf t0)) G.P.w G.P.r (G.P.lam0 (vOf t0)) (tN t0) Dd (kap t0) cStar)
    (hsat : Formalism.MainNotions.SelectionLemmas.IsSaturatedIn (G.M ⊓ Vr) G.M) (hSig : (m : ℝ) * ∑ t0 ∈ VVp, kap t0 ≤ 1 / 2)
    (τ : ℕ) (hτ : τ = e + ∑ t0 ∈ VVp, m * (tN t0 + Dd + 1))
    (NPf : Submodule G.O G.Fn)
    (hNPf : NPf = Submodule.span G.O {F' | ∃ VV' ⊆ VVp, ∃ F ∈ G.M,
      F' = foldY G m (VV'.toList.map vOf) (((p : G.O) ^ (∑ t0 ∈ VVp \ VV', SN t0)) • F)}) :
    NPf ⊓ G.M.map (((p : G.O) ^ τ) • LinearMap.id) ⊓ Vr ≤ (G.M ⊓ Vr).map (((p : G.O) ^ τ) • LinearMap.id) ∧
    ∃ l : ℕ, Module.length G.O (↥(G.M ⊓ Vr) ⧸
        (NPf ⊓ G.M.map (((p : G.O) ^ τ) • LinearMap.id) ⊓ Vr).comap (G.M ⊓ Vr).subtype) = l ∧
      (l : ℝ) ≤ ((Module.length G.O (G.O ⧸ Ideal.span {(p : G.O)})).toNat : ℝ) *
        ((G.d : ℝ) * ((τ : ℝ) + 2 * ((VVp.sup SN : ℕ) : ℝ) * ((m : ℝ) * ∑ t0 ∈ VVp, kap t0))) := by sorry
