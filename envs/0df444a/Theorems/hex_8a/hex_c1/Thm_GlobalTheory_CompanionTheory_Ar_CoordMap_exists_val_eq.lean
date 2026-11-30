-- Prove2me | Theorems.hex_8a.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_exists_val_eq
-- name    : GlobalTheory.CompanionTheory.Ar.CoordMap.exists_val_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:32:22.945509+00:00
-- url     : https://prove2.me/theorems/8ac1aaa4-5e86-40a9-a9e9-21ae6cbc3b83
-- title:
--   Coord Map: exists val eq
-- statement:
--   The Coord Map construction uses the exists val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L39-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L39-L64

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

theorem GlobalTheory.CompanionTheory.Ar.CoordMap.exists_val_eq {ζ : Spec (CommRingCat.of Ω) ⟶ W} (hg : IsCptGen ζ)
    (hall : ∀ q : W, genPt ζ ⤳ q) (a : Ω) (ha : ∀ q : Cpt ζ, a ∈ regAt ζ q) :
    ∃ s, (val ζ).hom s = a := by sorry
