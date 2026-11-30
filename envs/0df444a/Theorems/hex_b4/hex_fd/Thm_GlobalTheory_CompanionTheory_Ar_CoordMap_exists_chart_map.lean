-- Prove2me | Theorems.hex_b4.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_exists_chart_map
-- name    : GlobalTheory.CompanionTheory.Ar.CoordMap.exists_chart_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:32:13.297927+00:00
-- url     : https://prove2.me/theorems/b4fdc636-8789-40d9-8f02-b0f565e0bb7f
-- title:
--   Coord Map: exists chart map
-- statement:
--   The Coord Map construction uses the exists chart map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L281-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L281-L311

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordMap
variable {W Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
variable {X X' : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω') ⟶ X'}
  {i : Ω →+* Ω'} {κ : Type} {x : κ → Ω}
variable {o : Type} [CommRing o] [Algebra o Ω]

theorem GlobalTheory.CompanionTheory.Ar.CoordMap.exists_chart_map (tie : CoordTie o ξ x) (hg' : IsCptGen ξ') (hall : ∀ q, genPt ξ' ⤳ q)
    (ho : ∀ (r : o) (p' : Cpt ξ'), i (algebraMap o Ω r) ∈ regAt ξ' p') (c : κ) (hc : x c ≠ 0)
    (U : X.Opens) (hU : IsAffineOpen U) (hmem : ∀ q, q ∈ U ↔ ∃ h : genPt ξ ⤳ q, InChart ξ x c ⟨q, h⟩)
    (V : X'.Opens) (hV : ∀ q, q ∈ V → InChart ξ' (fun k => i (x k)) c ⟨q, hall q⟩)
    (ζ : Spec (CommRingCat.of Ω') ⟶ V.toScheme) (hζ : ζ ≫ V.ι = ξ')
    (θ : Spec (CommRingCat.of Ω) ⟶ U.toScheme) (hθ : θ ≫ U.ι = ξ) :
    ∃ g : V.toScheme ⟶ U.toScheme, ζ ≫ g = Spec.map (CommRingCat.ofHom i) ≫ θ := by sorry
