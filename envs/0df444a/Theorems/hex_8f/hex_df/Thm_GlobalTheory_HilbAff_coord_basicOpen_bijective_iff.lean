-- Prove2me | Theorems.hex_8f.hex_df.Thm_GlobalTheory_HilbAff_coord_basicOpen_bijective_iff
-- name    : GlobalTheory.HilbAff.coord_basicOpen_bijective_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:59:08.646821+00:00
-- url     : https://prove2.me/theorems/8fdffb72-b28d-4e3e-8349-87cd661f76c7
-- title:
--   Hilb Aff: coord basic Open bijective iff
-- statement:
--   The Hilb Aff construction uses the coord basic Open bijective iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertCoordinateMapBasicOpenBijective.lean#L37-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertCoordinateMapBasicOpenBijective.lean#L37-L80

import Mathlib
import Definitions.hex_da.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
import Definitions.hex_b2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertCoordinateMapBasicOpenBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GlobalTheory GlobalTheory.HilbAff

theorem GlobalTheory.HilbAff.coord_basicOpen_bijective_iff : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (N r : ℕ)
    (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N) (Z : Scheme.{0})
    (y : (GlobalTheory.HilbAff.functor A B r).obj (op Z)) (W : Z.affineOpens) (f : Γ(Z, W)),
    Function.Bijective (GlobalTheory.HilbAff.coord A B e σ y (Z.basicOpen f)) ↔
      Function.Bijective (LocalizedModule.map (Submonoid.powers f) (GlobalTheory.HilbAff.coord A B e σ y W)) := by sorry
