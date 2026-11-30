-- Prove2me | Theorems.hex_b5.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_HtLatModel_ga_isHTFormOver
-- name    : GlobalTheory.CompanionTheory.Ar.HtLatModel.ga_isHTFormOver
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:22:42.285306+00:00
-- url     : https://prove2.me/theorems/b5faf860-9a98-5528-904a-cc1b2052d117
-- title:
--   Ht Lat Model: ga is HTForm Over
-- statement:
--   The Ht Lat Model construction uses the ga is HTForm Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GaIsHTFormOver.lean#L99-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GaIsHTFormOver.lean#L99-L120

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_10.hex_1d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GaIsHTFormOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtLatModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.HtLatModel.ga_isHTFormOver {R : Type} [CommRing R] [IsDomain R] (x : Spec (CommRingCat.of R) ⟶ X) (k : R →+* Ω)
    (hk : Spec.map (CommRingCat.ofHom k) ≫ x = ξ) (N : ℕ) (hN : IsUnit (N : R)) :
    (LieInh.gaLie ξ).IsHTFormOver N x k LinearMap.id := by sorry
