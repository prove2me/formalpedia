-- Prove2me | Theorems.hex_d3.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_HtLatModel_ga_htLat_ne_bot
-- name    : GlobalTheory.CompanionTheory.Ar.HtLatModel.ga_htLat_ne_bot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:18:44.730607+00:00
-- url     : https://prove2.me/theorems/d3e67c59-72d2-4f3f-9d33-814808c1094d
-- title:
--   Ht Lat Model: ga ht Lat ne bot
-- statement:
--   The Ht Lat Model construction uses the ga ht Lat ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GaIsHTFormOver.lean#L130-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GaIsHTFormOver.lean#L130-L134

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

theorem GlobalTheory.CompanionTheory.Ar.HtLatModel.ga_htLat_ne_bot [IsIntegral X] (p : Cpt ξ) (N : ℕ) (hN : IsUnit (N : X.presheaf.stalk p.1)) :
    (LieInh.gaLie ξ).htLat N p ≠ ⊥ := by sorry
