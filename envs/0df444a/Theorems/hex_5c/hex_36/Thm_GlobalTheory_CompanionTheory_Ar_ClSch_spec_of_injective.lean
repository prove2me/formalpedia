-- Prove2me | Theorems.hex_5c.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_spec_of_injective
-- name    : GlobalTheory.CompanionTheory.Ar.ClSch.spec_of_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:31:28.505812+00:00
-- url     : https://prove2.me/theorems/5c368c81-ebbf-4185-94d8-05ded19f930d
-- title:
--   Cl Sch: spec of injective
-- statement:
--   The Cl Sch construction uses the spec of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L469-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L469-L478

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory
variable {Ω : Type} [Field Ω] {X : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.Ar.ClSch.spec_of_injective {B : Type} [CommRing B] (θ : B →+* Ω) (hθ : Function.Injective θ)
    (p : Spec (.of B)) : genPt (Spec.map (CommRingCat.ofHom θ)) ⤳ p := by sorry
