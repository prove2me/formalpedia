-- Prove2me | Theorems.hex_62.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_vertFactor_eq_40cfd8ddd9b5
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_vertFactor_eq_40cfd8ddd9b5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:34:52.741741+00:00
-- url     : https://prove2.me/theorems/62d3bfe3-fde5-5518-ba37-bfaaf4675823
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth vert Factor eq 40cfd8ddd9b5: P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth vert Factor eq 40cfd8ddd9b5
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth vert Factor eq 40cfd8ddd9b5 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth vert Factor eq 40cfd8ddd9b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L234-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L234-L298

import Mathlib
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_vertFactor_eq_40cfd8ddd9b5 (D : ComponentData II Ψ K ι Ω E) {p : ℕ} (hp : p ∈ D.S) {w : (Σ k, ι k) → ℂ}
    (hw : w ∈ mcPts (mCoordIdeal D.y)) {dG dH : K → ℕ} {G H : MRing ι} (hG : IsMultiHomog G dG)
    (hH : IsMultiHomog H dH) (hdeg : (fun k => (dG k : ℤ) - dH k) = D.vdeg p)
    (hrel : aeval D.y G * aeval D.y (D.vden p) = aeval D.y (D.vnum p) * aeval D.y H)
    (hHw : eval w (map (Int.castRingHom ℂ) H) ≠ 0) :
    D.vertFactor p w = ‖eval w (map (Int.castRingHom ℂ) G) / eval w (map (Int.castRingHom ℂ) H)‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VertFactorSmooth».«vertFactor_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_vertFactor_eq_40cfd8ddd9b5
