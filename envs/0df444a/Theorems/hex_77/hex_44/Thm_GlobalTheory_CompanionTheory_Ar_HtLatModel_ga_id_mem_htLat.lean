-- Prove2me | Theorems.hex_77.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_HtLatModel_ga_id_mem_htLat
-- name    : GlobalTheory.CompanionTheory.Ar.HtLatModel.ga_id_mem_htLat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:22:47.621744+00:00
-- url     : https://prove2.me/theorems/7744dc86-d912-5692-9436-db6d8053edc4
-- title:
--   Ht Lat Model: ga id mem ht Lat
-- statement:
--   The Ht Lat Model construction uses the ga id mem ht Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GaIsHTFormOver.lean#L122-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GaIsHTFormOver.lean#L122-L128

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

theorem GlobalTheory.CompanionTheory.Ar.HtLatModel.ga_id_mem_htLat (p : Cpt ξ) [IsDomain (X.presheaf.stalk p.1)] (N : ℕ)
    (hN : IsUnit (N : X.presheaf.stalk p.1)) :
    (LinearMap.id : Module.Dual Ω Ω) ∈ (LieInh.gaLie ξ).htLat N p := by sorry
